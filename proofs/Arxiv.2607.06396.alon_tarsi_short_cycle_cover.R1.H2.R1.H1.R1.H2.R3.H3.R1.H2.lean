import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H2_R3_H3_R1

-- Step Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H2.R3.H3.R1.H2: hypothesis H2 of reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H2.R3.H3.R1
-- Credit: @CainMinami
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H2.R3.H3.R1.H1.lean (via LTS Wiki)

/-
# Petersen pullback for bridgeless subcubic graphs with 16 degree-3 vertices
-/

namespace PetH2

open Finset

/- ### Part 1: Petersen Graph Combinatorics (Fast Bitmask Verification) -/

def pStar : Fin 10 → Finset (Fin 15) :=
  ![{0, 4, 5}, {0, 1, 6}, {1, 2, 7}, {2, 3, 8}, {3, 4, 9},
    {5, 10, 13}, {6, 11, 14}, {7, 10, 12}, {8, 11, 13}, {9, 12, 14}]

def pStarTriple : Fin 10 → Fin 15 × Fin 15 × Fin 15 :=
  ![(0, 4, 5), (0, 1, 6), (1, 2, 7), (2, 3, 8), (3, 4, 9),
    (5, 10, 13), (6, 11, 14), (7, 10, 12), (8, 11, 13), (9, 12, 14)]

def tripleMask (a b c : Fin 15) : ℕ :=
  (1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val)

def pStarMask (w : Fin 10) : ℕ :=
  let t := pStarTriple w
  tripleMask t.1 t.2.1 t.2.2

lemma card_pStar (w : Fin 10) : (pStar w).card = 3 := by
  fin_cases w <;> decide

lemma pStar_eq_triple (w : Fin 10) :
    let t := pStarTriple w
    pStar w = {t.1, t.2.1, t.2.2} := by
  fin_cases w <;> decide

lemma mem_pStar_iff_bit (w : Fin 10) (e : Fin 15) :
    e ∈ pStar w ↔ ((pStarMask w >>> e.val) &&& 1 = 1) := by
  revert w e; decide +kernel

lemma triple_eq_pStar_of_mask (w : Fin 10) (a b c : Fin 15)
    (h : tripleMask a b c = pStarMask w) :
    ({a, b, c} : Finset (Fin 15)) = pStar w := by
  ext e
  rw [mem_pStar_iff_bit, ← h]
  have h1 : ∀ (x e : Fin 15), (1 <<< x.val).testBit e.val = decide (e = x) := by
    decide +kernel
  have hbit : ∀ m : ℕ, ((m >>> e.val) &&& 1 = 1) ↔ m.testBit e.val = true := fun m => by
    rw [Nat.testBit, Nat.and_one_is_mod]
    have hlt : (m >>> e.val) % 2 < 2 := Nat.mod_lt _ (by omega)
    cases hmod : ((m >>> e.val) % 2) with
    | zero => simp [hmod]
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; simp [hmod]
  rw [hbit, tripleMask, Nat.testBit_or, Nat.testBit_or, h1, h1, h1]
  simp only [Bool.or_eq_true, decide_eq_true_eq, mem_insert, mem_singleton]
  tauto

def pEdgeEnds : Fin 15 → Fin 10 × Fin 10 :=
  ![(0, 1), (1, 2), (2, 3), (3, 4), (0, 4),
    (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
    (5, 7), (6, 8), (7, 9), (5, 8), (6, 9)]

def pAdjBool (u v : Fin 10) : Bool :=
  (List.finRange 15).any (fun e =>
    let p := pEdgeEnds e
    (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u))

def pEdgeOf (u v : Fin 10) : Option (Fin 15) :=
  (List.finRange 15).find? (fun e =>
    let p := pEdgeEnds e
    (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u))

def endsToEdge (u v : Fin 10) : Fin 15 :=
  (pEdgeOf u v).getD 0

lemma pStar_iff_ends (w : Fin 10) (e : Fin 15) :
    e ∈ pStar w ↔ (pEdgeEnds e).1 = w ∨ (pEdgeEnds e).2 = w := by
  revert w e; decide +kernel

-- Kneser KG(5,2) vertex encoding as 5-bit masks
def pVertElems : Fin 10 → Fin 5 × Fin 5 :=
  ![(0, 1), (2, 3), (0, 4), (1, 2), (3, 4), (2, 4), (1, 4), (1, 3), (0, 3), (0, 2)]

def pVertMask (w : Fin 10) : ℕ :=
  let uv := pVertElems w
  (1 <<< uv.1.val) ||| (1 <<< uv.2.val)

def maskToVert (m : ℕ) : Fin 10 :=
  ((List.finRange 10).find? (fun w => pVertMask w == m)).getD 0

def pEdgeMiss : Fin 15 → Fin 5 :=
  ![4, 1, 3, 0, 2, 3, 0, 2, 4, 1, 0, 2, 4, 1, 3]

def starPermFn (w : Fin 10) (a b : Fin 15) (x : Fin 5) : Fin 5 :=
  let uv := pVertElems w
  if x == uv.1 then 0
  else if x == uv.2 then 1
  else if x == pEdgeMiss a then 4
  else if x == pEdgeMiss b then 2
  else 3

def starInvFn (w : Fin 10) (a b c : Fin 15) (y : Fin 5) : Fin 5 :=
  let uv := pVertElems w
  match y.val with
  | 0 => uv.1
  | 1 => uv.2
  | 4 => pEdgeMiss a
  | 2 => pEdgeMiss b
  | _ => pEdgeMiss c

def fnActV (f : Fin 5 → Fin 5) (w : Fin 10) : Fin 10 :=
  let uv := pVertElems w
  maskToVert ((1 <<< (f uv.1).val) ||| (1 <<< (f uv.2).val))

def fnActE (f : Fin 5 → Fin 5) (e : Fin 15) : Fin 15 :=
  let p := pEdgeEnds e
  endsToEdge (fnActV f p.1) (fnActV f p.2)

def perm3 (p : Fin 6) (t : Fin 15 × Fin 15 × Fin 15) : Fin 15 × Fin 15 × Fin 15 :=
  match p.val with
  | 0 => (t.1, t.2.1, t.2.2)
  | 1 => (t.1, t.2.2, t.2.1)
  | 2 => (t.2.1, t.1, t.2.2)
  | 3 => (t.2.1, t.2.2, t.1)
  | 4 => (t.2.2, t.1, t.2.1)
  | _ => (t.2.2, t.2.1, t.1)

lemma starPerm_inv_fin5 :
    ∀ w : Fin 10, ∀ p : Fin 6, ∀ x : Fin 5,
      let t := perm3 p (pStarTriple w)
      let f := starPermFn w t.1 t.2.1
      let g := starInvFn w t.1 t.2.1 t.2.2
      g (f x) = x ∧ f (g x) = x := by
  decide +kernel

lemma star_to_zero_all :
    ∀ w : Fin 10, ∀ p : Fin 6,
      let t := perm3 p (pStarTriple w)
      let f := starPermFn w t.1 t.2.1
      let g := starInvFn w t.1 t.2.1 t.2.2
      fnActV f w = 0 ∧ fnActE f t.1 = 0 ∧ fnActE f t.2.1 = 4 ∧ fnActE f t.2.2 = 5 ∧
      fnActV g 0 = w ∧ fnActE g 0 = t.1 ∧ fnActE g 4 = t.2.1 ∧ fnActE g 5 = t.2.2 := by
  decide +kernel

lemma ordered_star_mem_perm3 (w : Fin 10) (a b c : Fin 15)
    (ha : a ∈ pStar w) (hb : b ∈ pStar w) (hc : c ∈ pStar w)
    (h12 : a ≠ b) (h13 : a ≠ c) (h23 : b ≠ c) :
    ∃ p : Fin 6, perm3 p (pStarTriple w) = (a, b, c) := by
  have ht := pStar_eq_triple w
  dsimp only at ht
  rw [ht, mem_insert, mem_insert, mem_singleton] at ha hb hc
  rcases ha with rfl | rfl | rfl <;> rcases hb with hb | hb | hb <;> rcases hc with hc | hc | hc
  all_goals first
    | exact absurd hb.symm h12
    | exact absurd hc.symm h13
    | exact absurd (hb.trans hc.symm) h23
    | exact ⟨0, by rw [hb, hc]; rfl⟩
    | exact ⟨1, by rw [hb, hc]; rfl⟩
    | exact ⟨2, by rw [hb, hc]; rfl⟩
    | exact ⟨3, by rw [hb, hc]; rfl⟩
    | exact ⟨4, by rw [hb, hc]; rfl⟩
    | exact ⟨5, by rw [hb, hc]; rfl⟩

lemma pVertElems_ne : ∀ w : Fin 10, (pVertElems w).1 ≠ (pVertElems w).2 := by
  decide +kernel

lemma pVertMask_maskToVert : ∀ a b : Fin 5, a ≠ b →
    pVertMask (maskToVert ((1 <<< a.val) ||| (1 <<< b.val))) = (1 <<< a.val) ||| (1 <<< b.val) := by
  decide +kernel

lemma pVertMask_inj : ∀ u v : Fin 10, pVertMask u = pVertMask v → u = v := by
  decide +kernel

lemma mask2_eq_iff : ∀ a b c d : Fin 5, a ≠ b → c ≠ d →
    (((1 <<< a.val) ||| (1 <<< b.val)) = ((1 <<< c.val) ||| (1 <<< d.val)) ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
  decide +kernel

lemma disj_mask2 : ∀ a b c d : Fin 5,
    ((((1 <<< a.val) ||| (1 <<< b.val)) &&& ((1 <<< c.val) ||| (1 <<< d.val))) = 0) ↔
      (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) := by
  decide +kernel

lemma pEdgeEnds_disj : ∀ e : Fin 15,
    (pVertMask (pEdgeEnds e).1 &&& pVertMask (pEdgeEnds e).2) = 0 := by
  decide +kernel

lemma endsToEdge_of_disj : ∀ u v : Fin 10,
    (pVertMask u &&& pVertMask v) = 0 →
    let q := pEdgeEnds (endsToEdge u v)
    (q.1 = u ∧ q.2 = v) ∨ (q.1 = v ∧ q.2 = u) := by
  decide +kernel

lemma pEdgeEnds_sym2_inj' : ∀ e1 e2 : Fin 15,
    s((pEdgeEnds e1).1, (pEdgeEnds e1).2) = s((pEdgeEnds e2).1, (pEdgeEnds e2).2) → e1 = e2 := by
  decide +kernel

lemma fnActV_inj_of_inj {f : Fin 5 → Fin 5} (hf : Function.Injective f) :
    Function.Injective (fnActV f) := by
  intro u v huv
  have hmu := pVertMask_maskToVert (f (pVertElems u).1) (f (pVertElems u).2) (hf.ne (pVertElems_ne u))
  have hmv := pVertMask_maskToVert (f (pVertElems v).1) (f (pVertElems v).2) (hf.ne (pVertElems_ne v))
  change pVertMask (fnActV f u) = _ at hmu
  change pVertMask (fnActV f v) = _ at hmv
  have hmask : ((1 <<< (f (pVertElems u).1).val) ||| (1 <<< (f (pVertElems u).2).val)) =
      ((1 <<< (f (pVertElems v).1).val) ||| (1 <<< (f (pVertElems v).2).val)) := by
    rw [← hmu, ← hmv]; exact congrArg pVertMask huv
  have hpair := (mask2_eq_iff _ _ _ _ (hf.ne (pVertElems_ne u)) (hf.ne (pVertElems_ne v))).mp hmask
  apply pVertMask_inj
  unfold pVertMask; dsimp only
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hf h1, hf h2]
  · rw [hf h1, hf h2, Nat.or_comm]

lemma ends_of_inj {f : Fin 5 → Fin 5} (hf : Function.Injective f) (e : Fin 15) :
    s((pEdgeEnds (fnActE f e)).1, (pEdgeEnds (fnActE f e)).2) =
      s(fnActV f (pEdgeEnds e).1, fnActV f (pEdgeEnds e).2) := by
  let u := (pEdgeEnds e).1
  let v := (pEdgeEnds e).2
  have hduv : (pVertMask u &&& pVertMask v) = 0 := pEdgeEnds_disj e
  unfold pVertMask at hduv
  dsimp only at hduv
  have hne4 := (disj_mask2 _ _ _ _).mp hduv
  have hd' : (pVertMask (fnActV f u) &&& pVertMask (fnActV f v)) = 0 := by
    change (pVertMask (maskToVert ((1 <<< (f (pVertElems u).1).val) ||| (1 <<< (f (pVertElems u).2).val))) &&&
      pVertMask (maskToVert ((1 <<< (f (pVertElems v).1).val) ||| (1 <<< (f (pVertElems v).2).val)))) = 0
    rw [pVertMask_maskToVert _ _ (hf.ne (pVertElems_ne u)),
        pVertMask_maskToVert _ _ (hf.ne (pVertElems_ne v))]
    exact (disj_mask2 _ _ _ _).mpr ⟨hf.ne hne4.1, hf.ne hne4.2.1, hf.ne hne4.2.2.1, hf.ne hne4.2.2.2⟩
  rcases endsToEdge_of_disj (fnActV f u) (fnActV f v) hd' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · change s((pEdgeEnds (endsToEdge (fnActV f u) (fnActV f v))).1,
      (pEdgeEnds (endsToEdge (fnActV f u) (fnActV f v))).2) = _
    rw [h1, h2]
  · change s((pEdgeEnds (endsToEdge (fnActV f u) (fnActV f v))).1,
      (pEdgeEnds (endsToEdge (fnActV f u) (fnActV f v))).2) = _
    rw [h1, h2, Sym2.eq_swap]

lemma fnActE_inj_of_inj {f : Fin 5 → Fin 5} (hf : Function.Injective f) :
    Function.Injective (fnActE f) := by
  intro e1 e2 heq
  apply pEdgeEnds_sym2_inj'
  have h1 := ends_of_inj hf e1
  have h2 := ends_of_inj hf e2
  rw [heq] at h1
  have h3 := h1.symm.trans h2
  have hmap : Sym2.map (fnActV f) s((pEdgeEnds e1).1, (pEdgeEnds e1).2) =
      Sym2.map (fnActV f) s((pEdgeEnds e2).1, (pEdgeEnds e2).2) := by
    simpa [Sym2.map_mk] using h3
  exact Sym2.map.injective (fnActV_inj_of_inj hf) hmap

lemma image_pStar_of_inj {f : Fin 5 → Fin 5} (hf : Function.Injective f) (w : Fin 10) :
    (pStar w).image (fnActE f) = pStar (fnActV f w) := by
  apply Finset.eq_of_subset_of_card_le
  · intro e' he'
    rw [mem_image] at he'
    obtain ⟨e, he, rfl⟩ := he'
    rw [pStar_iff_ends] at he ⊢
    have hmem : fnActV f w ∈ s((pEdgeEnds (fnActE f e)).1, (pEdgeEnds (fnActE f e)).2) := by
      rw [ends_of_inj hf e, Sym2.mem_iff]
      exact he.imp (fun h => by rw [h]) (fun h => by rw [h])
    rw [Sym2.mem_iff] at hmem
    exact hmem.imp Eq.symm Eq.symm
  · rw [Finset.card_image_of_injective _ (fnActE_inj_of_inj hf), card_pStar, card_pStar]

lemma pAut_ordered_star {w1 w2 : Fin 10} {a1 b1 c1 a2 b2 c2 : Fin 15}
    (ha1 : a1 ∈ pStar w1) (hb1 : b1 ∈ pStar w1) (hc1 : c1 ∈ pStar w1)
    (h12 : a1 ≠ b1) (h13 : a1 ≠ c1) (h23 : b1 ≠ c1)
    (ha2 : a2 ∈ pStar w2) (hb2 : b2 ∈ pStar w2) (hc2 : c2 ∈ pStar w2)
    (h12' : a2 ≠ b2) (h13' : a2 ≠ c2) (h23' : b2 ≠ c2) :
    ∃ (fe : Fin 15 → Fin 15) (fv : Fin 10 → Fin 10),
      fe a1 = a2 ∧ fe b1 = b2 ∧ fe c1 = c2 ∧
      ∀ w : Fin 10, (pStar w).image fe = pStar (fv w) := by
  obtain ⟨p1, hp1⟩ := ordered_star_mem_perm3 w1 a1 b1 c1 ha1 hb1 hc1 h12 h13 h23
  obtain ⟨p2, hp2⟩ := ordered_star_mem_perm3 w2 a2 b2 c2 ha2 hb2 hc2 h12' h13' h23'
  have h1 := star_to_zero_all w1 p1
  have h2 := star_to_zero_all w2 p2
  rw [hp1] at h1
  rw [hp2] at h2
  obtain ⟨_, hfa, hfb, hfc, _, _, _, _⟩ := h1
  obtain ⟨_, _, _, _, _, hga, hgb, hgc⟩ := h2
  let f1 := starPermFn w1 a1 b1
  let g2 := starInvFn w2 a2 b2 c2
  have hinv1 : ∀ x : Fin 5, starInvFn w1 a1 b1 c1 (f1 x) = x := fun x => by
    have hx := (starPerm_inv_fin5 w1 p1 x).1; rw [hp1] at hx; exact hx
  have hinv2 : ∀ x : Fin 5, starPermFn w2 a2 b2 (g2 x) = x := fun x => by
    have hx := (starPerm_inv_fin5 w2 p2 x).2; rw [hp2] at hx; exact hx
  have hf1inj : Function.Injective f1 := Function.LeftInverse.injective hinv1
  have hg2inj : Function.Injective g2 := Function.LeftInverse.injective hinv2
  refine ⟨fnActE g2 ∘ fnActE f1, fnActV g2 ∘ fnActV f1, ?_, ?_, ?_, ?_⟩
  · change fnActE g2 (fnActE f1 a1) = a2; rw [hfa, hga]
  · change fnActE g2 (fnActE f1 b1) = b2; rw [hfb, hgb]
  · change fnActE g2 (fnActE f1 c1) = c2; rw [hfc, hgc]
  · intro w
    rw [← Finset.image_image, image_pStar_of_inj hf1inj w, image_pStar_of_inj hg2inj]
    rfl

lemma pAut_edge (e1 e2 : Fin 15) :
    ∃ (fe : Fin 15 → Fin 15) (fv : Fin 10 → Fin 10),
      fe e1 = e2 ∧ ∀ w : Fin 10, (pStar w).image fe = pStar (fv w) := by
  have hex : ∀ e : Fin 15, ∃ w b c, e ∈ pStar w ∧ b ∈ pStar w ∧ c ∈ pStar w ∧
      e ≠ b ∧ e ≠ c ∧ b ≠ c := by
    intro e
    have ht_dist : ∀ w : Fin 10,
        (pStarTriple w).1 ≠ (pStarTriple w).2.1 ∧
        (pStarTriple w).1 ≠ (pStarTriple w).2.2 ∧
        (pStarTriple w).2.1 ≠ (pStarTriple w).2.2 := by decide +kernel
    let w := (pEdgeEnds e).1
    have hew : e ∈ pStar w := (pStar_iff_ends w e).2 (Or.inl rfl)
    have htri := pStar_eq_triple w
    dsimp only at htri
    obtain ⟨hd12, hd13, hd23⟩ := ht_dist w
    have hmem1 : (pStarTriple w).1 ∈ pStar w := by rw [htri]; simp
    have hmem2 : (pStarTriple w).2.1 ∈ pStar w := by rw [htri]; simp
    have hmem3 : (pStarTriple w).2.2 ∈ pStar w := by rw [htri]; simp
    rw [htri, mem_insert, mem_insert, mem_singleton] at hew
    rcases hew with heq | heq | heq
    · exact ⟨w, (pStarTriple w).2.1, (pStarTriple w).2.2, heq ▸ hmem1, hmem2, hmem3, heq ▸ hd12, heq ▸ hd13, hd23⟩
    · exact ⟨w, (pStarTriple w).1, (pStarTriple w).2.2, heq ▸ hmem2, hmem1, hmem3, heq ▸ hd12.symm, heq ▸ hd23, hd13⟩
    · exact ⟨w, (pStarTriple w).1, (pStarTriple w).2.1, heq ▸ hmem3, hmem1, hmem2, heq ▸ hd13.symm, heq ▸ hd23.symm, hd12⟩
  obtain ⟨w1, b1, c1, ha1, hb1, hc1, h12, h13, h23⟩ := hex e1
  obtain ⟨w2, b2, c2, ha2, hb2, hc2, h12', h13', h23'⟩ := hex e2
  obtain ⟨fe, fv, hfe, _, _, hfs⟩ :=
    pAut_ordered_star ha1 hb1 hc1 h12 h13 h23 ha2 hb2 hc2 h12' h13' h23'
  exact ⟨fe, fv, hfe, hfs⟩

def pBadPair (x y : Fin 15) : Bool :=
  let px := pEdgeEnds x
  let py := pEdgeEnds y
  px.1 != py.1 && px.1 != py.2 && px.2 != py.1 && px.2 != py.2 &&
  !(pAdjBool px.1 py.1) && !(pAdjBool px.1 py.2) &&
  !(pAdjBool px.2 py.1) && !(pAdjBool px.2 py.2)

-- Explicit 4-cycle extension witnesses for x = 0 and any good y : Fin 15
def goodExtZero : Fin 15 → Fin 15 × Fin 15 × Fin 15 × Fin 15 × Fin 10 × Fin 10 × Fin 10 × Fin 10 :=
  ![(4, 5, 4, 5, 0, 0, 0, 0),
    (6, 0, 6, 1, 1, 1, 1, 1),
    (1, 7, 1, 6, 1, 2, 2, 1),
    (4, 9, 4, 5, 0, 4, 4, 0),
    (5, 0, 5, 4, 0, 0, 0, 0),
    (4, 0, 4, 5, 0, 0, 0, 0),
    (1, 0, 1, 6, 1, 1, 1, 1),
    (1, 2, 1, 6, 1, 2, 2, 1),
    (0, 0, 0, 0, 0, 0, 0, 0),
    (4, 3, 4, 5, 0, 4, 4, 0),
    (5, 13, 5, 4, 0, 5, 5, 0),
    (6, 14, 6, 1, 1, 6, 6, 1),
    (0, 0, 0, 0, 0, 0, 0, 0),
    (5, 10, 5, 4, 0, 5, 5, 0),
    (6, 11, 6, 1, 1, 6, 6, 1)]

lemma goodExtZero_ok :
    ∀ y : Fin 15, pBadPair 0 y = false →
      let t := goodExtZero y
      tripleMask 0 t.1 t.2.2.2.1 = pStarMask t.2.2.2.2.1 ∧
      tripleMask y t.1 t.2.1 = pStarMask t.2.2.2.2.2.1 ∧
      tripleMask y t.2.1 t.2.2.1 = pStarMask t.2.2.2.2.2.2.1 ∧
      tripleMask 0 t.2.2.1 t.2.2.2.1 = pStarMask t.2.2.2.2.2.2.2 := by
  decide +kernel

lemma fnActV_id (w : Fin 10) : fnActV id w = w := by
  revert w; decide +kernel

lemma fnActE_id (e : Fin 15) : fnActE id e = e := by
  revert e; decide +kernel

lemma fnActV_comp (g f : Fin 5 → Fin 5) (hbij : Function.Bijective f) (w : Fin 10) :
    fnActV g (fnActV f w) = fnActV (g ∘ f) w := by
  have h1 : ∀ a b : Fin 5, a ≠ b → pVertElems (maskToVert ((1 <<< a.val) ||| (1 <<< b.val))) = (a, b) ∨
      pVertElems (maskToVert ((1 <<< a.val) ||| (1 <<< b.val))) = (b, a) := by
    decide +kernel
  have hne : (pVertElems w).1 ≠ (pVertElems w).2 := by revert w; decide +kernel
  have hne' : f (pVertElems w).1 ≠ f (pVertElems w).2 := fun h => hne (hbij.1 h)
  unfold fnActV
  rcases h1 (f (pVertElems w).1) (f (pVertElems w).2) hne' with h | h
  · dsimp only; rw [h]; rfl
  · dsimp only; rw [h, Nat.or_comm]; rfl

lemma pAdjBool_iff (u v : Fin 10) :
    pAdjBool u v = true ↔ ∃ e : Fin 15, s((pEdgeEnds e).1, (pEdgeEnds e).2) = s(u, v) := by
  revert u v; decide +kernel

lemma pBadPair_iff (x y : Fin 15) :
    pBadPair x y = true ↔
      (pEdgeEnds x).1 ≠ (pEdgeEnds y).1 ∧ (pEdgeEnds x).1 ≠ (pEdgeEnds y).2 ∧
      (pEdgeEnds x).2 ≠ (pEdgeEnds y).1 ∧ (pEdgeEnds x).2 ≠ (pEdgeEnds y).2 ∧
      pAdjBool (pEdgeEnds x).1 (pEdgeEnds y).1 = false ∧
      pAdjBool (pEdgeEnds x).1 (pEdgeEnds y).2 = false ∧
      pAdjBool (pEdgeEnds x).2 (pEdgeEnds y).1 = false ∧
      pAdjBool (pEdgeEnds x).2 (pEdgeEnds y).2 = false := by
  simp only [pBadPair, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne]
  tauto

lemma pBadPair_preserved_of_iso (fv : Fin 10 ≃ Fin 10) (fe : Fin 15 ≃ Fin 15)
    (hends : ∀ e : Fin 15, s((pEdgeEnds (fe e)).1, (pEdgeEnds (fe e)).2) =
      s(fv (pEdgeEnds e).1, fv (pEdgeEnds e).2))
    (x y : Fin 15) : pBadPair (fe x) (fe y) = pBadPair x y := by
  have hadj : ∀ u v : Fin 10, pAdjBool (fv u) (fv v) = pAdjBool u v := by
    intro u v
    apply Bool.eq_iff_iff.mpr
    rw [pAdjBool_iff, pAdjBool_iff]
    constructor
    · rintro ⟨e, he⟩
      refine ⟨fe.symm e, ?_⟩
      have h := hends (fe.symm e)
      rw [fe.apply_symm_apply, he] at h
      have hmap := congrArg (Sym2.map fv.symm) h.symm
      simpa [Sym2.map_mk] using hmap
    · rintro ⟨e, he⟩
      refine ⟨fe e, ?_⟩
      rw [hends e]
      have hmap := congrArg (Sym2.map fv) he
      simpa [Sym2.map_mk] using hmap
  have hpair : ∀ e : Fin 15,
      ((pEdgeEnds (fe e)).1 = fv (pEdgeEnds e).1 ∧ (pEdgeEnds (fe e)).2 = fv (pEdgeEnds e).2) ∨
      ((pEdgeEnds (fe e)).1 = fv (pEdgeEnds e).2 ∧ (pEdgeEnds (fe e)).2 = fv (pEdgeEnds e).1) := by
    intro e
    have h := hends e
    rwa [Sym2.eq_iff] at h
  apply Bool.eq_iff_iff.mpr
  rw [pBadPair_iff, pBadPair_iff]
  rcases hpair x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hpair y with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
    simp only [hx1, hx2, hy1, hy2, ne_eq, EmbeddingLike.apply_eq_iff_eq, hadj] <;> tauto

lemma starPerm_equiv (w : Fin 10) (p : Fin 6) :
    let t := perm3 p (pStarTriple w)
    let f := starPermFn w t.1 t.2.1
    let g := starInvFn w t.1 t.2.1 t.2.2
    ∃ (fv : Fin 10 ≃ Fin 10) (fe : Fin 15 ≃ Fin 15),
      (∀ x, fv x = fnActV f x) ∧ (∀ x, fv.symm x = fnActV g x) ∧
      (∀ e, fe e = fnActE f e) ∧ (∀ e, fe.symm e = fnActE g e) ∧
      (∀ e, s((pEdgeEnds (fe e)).1, (pEdgeEnds (fe e)).2) =
        s(fv (pEdgeEnds e).1, fv (pEdgeEnds e).2)) := by
  dsimp only
  set t := perm3 p (pStarTriple w)
  let f := starPermFn w t.1 t.2.1
  let g := starInvFn w t.1 t.2.1 t.2.2
  have hgf : g ∘ f = id := funext (fun x => (starPerm_inv_fin5 w p x).1)
  have hfg : f ∘ g = id := funext (fun x => (starPerm_inv_fin5 w p x).2)
  have hfbij : Function.Bijective f := Function.bijective_iff_has_inverse.mpr ⟨g, fun x => (starPerm_inv_fin5 w p x).1, fun x => (starPerm_inv_fin5 w p x).2⟩
  have hgbij : Function.Bijective g := Function.bijective_iff_has_inverse.mpr ⟨f, fun x => (starPerm_inv_fin5 w p x).2, fun x => (starPerm_inv_fin5 w p x).1⟩
  have hv1 : ∀ x : Fin 10, fnActV g (fnActV f x) = x := fun x => by
    rw [fnActV_comp g f hfbij, hgf, fnActV_id]
  have hv2 : ∀ x : Fin 10, fnActV f (fnActV g x) = x := fun x => by
    rw [fnActV_comp f g hgbij, hfg, fnActV_id]
  have he1 : ∀ e : Fin 15, fnActE g (fnActE f e) = e := by
    intro e
    apply pEdgeEnds_sym2_inj'
    rw [ends_of_inj hgbij.1]
    have h := congrArg (Sym2.map (fnActV g)) (ends_of_inj hfbij.1 e)
    simp only [Sym2.map_mk] at h
    change s(fnActV g (pEdgeEnds (fnActE f e)).1, fnActV g (pEdgeEnds (fnActE f e)).2) = _
    rw [h, hv1, hv1]
  have he2 : ∀ e : Fin 15, fnActE f (fnActE g e) = e := by
    intro e
    apply pEdgeEnds_sym2_inj'
    rw [ends_of_inj hfbij.1]
    have h := congrArg (Sym2.map (fnActV f)) (ends_of_inj hgbij.1 e)
    simp only [Sym2.map_mk] at h
    change s(fnActV f (pEdgeEnds (fnActE g e)).1, fnActV f (pEdgeEnds (fnActE g e)).2) = _
    rw [h, hv2, hv2]
  refine ⟨⟨fnActV f, fnActV g, hv1, hv2⟩, ⟨fnActE f, fnActE g, he1, he2⟩,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun e => ends_of_inj hfbij.1 e⟩

lemma pGood_four_cycle_ext (x y : Fin 15) (hgood : pBadPair x y = false) :
    ∃ c1 c2 c3 c4 : Fin 15, ∃ wa wb wc wd : Fin 10,
      ({x, c1, c4} : Finset (Fin 15)) = pStar wa ∧
      ({y, c1, c2} : Finset (Fin 15)) = pStar wb ∧
      ({y, c2, c3} : Finset (Fin 15)) = pStar wc ∧
      ({x, c3, c4} : Finset (Fin 15)) = pStar wd := by
  have hex : ∀ e : Fin 15, ∃ w : Fin 10, ∃ p : Fin 6, (perm3 p (pStarTriple w)).1 = e := by
    intro e
    let w := (pEdgeEnds e).1
    have hew : e ∈ pStar w := (pStar_iff_ends w e).2 (Or.inl rfl)
    have htri := pStar_eq_triple w
    dsimp only at htri
    rw [htri, mem_insert, mem_insert, mem_singleton] at hew
    rcases hew with heq | heq | heq
    · exact ⟨w, 0, heq.symm⟩
    · exact ⟨w, 2, heq.symm⟩
    · exact ⟨w, 4, heq.symm⟩
  obtain ⟨w, p, hwp⟩ := hex x
  have hall := star_to_zero_all w p
  obtain ⟨fv, fe, _, _, hfe, hfes, hends⟩ := starPerm_equiv w p
  set t := perm3 p (pStarTriple w) with ht
  let f := starPermFn w t.1 t.2.1
  let g := starInvFn w t.1 t.2.1 t.2.2
  have hfg : ∀ e : Fin 15, fnActE g (fnActE f e) = e := fun e => by
    rw [← hfe, ← hfes, fe.symm_apply_apply]
  have hfx : fnActE f x = 0 := by rw [← hwp]; exact hall.2.1
  have hgood' : pBadPair 0 (fnActE f y) = false := by
    rw [← hfx, ← hfe x, ← hfe y, pBadPair_preserved_of_iso fv fe hends x y, hgood]
  have h0 := goodExtZero_ok (fnActE f y) hgood'
  set r := goodExtZero (fnActE f y)
  have ha0 := triple_eq_pStar_of_mask r.2.2.2.2.1 0 r.1 r.2.2.2.1 h0.1
  have hb0 := triple_eq_pStar_of_mask r.2.2.2.2.2.1 (fnActE f y) r.1 r.2.1 h0.2.1
  have hc0 := triple_eq_pStar_of_mask r.2.2.2.2.2.2.1 (fnActE f y) r.2.1 r.2.2.1 h0.2.2.1
  have hd0 := triple_eq_pStar_of_mask r.2.2.2.2.2.2.2 0 r.2.2.1 r.2.2.2.1 h0.2.2.2
  have hginj : Function.Injective g :=
    Function.LeftInverse.injective (fun x => (starPerm_inv_fin5 w p x).2)
  have hg0 : fnActE g 0 = x := by rw [← hwp]; exact hall.2.2.2.2.2.1
  refine ⟨fnActE g r.1, fnActE g r.2.1, fnActE g r.2.2.1, fnActE g r.2.2.2.1,
    fnActV g r.2.2.2.2.1, fnActV g r.2.2.2.2.2.1, fnActV g r.2.2.2.2.2.2.1, fnActV g r.2.2.2.2.2.2.2,
    ?_, ?_, ?_, ?_⟩
  · rw [← image_pStar_of_inj hginj, ← ha0, image_insert, image_insert, image_singleton, hg0]
  · rw [← image_pStar_of_inj hginj, ← hb0, image_insert, image_insert, image_singleton, hfg y]
  · rw [← image_pStar_of_inj hginj, ← hc0, image_insert, image_insert, image_singleton, hfg y]
  · rw [← image_pStar_of_inj hginj, ← hd0, image_insert, image_insert, image_singleton, hg0]

lemma fin3_four_cycle_ext (x y : Fin 3) :
    ∃ c1 c2 c3 c4 : Fin 3,
      ({x, c1, c4} : Finset (Fin 3)) = Finset.univ ∧
      ({y, c1, c2} : Finset (Fin 3)) = Finset.univ ∧
      ({y, c2, c3} : Finset (Fin 3)) = Finset.univ ∧
      ({x, c3, c4} : Finset (Fin 3)) = Finset.univ := by
  revert x y; decide

-- Four explicit 3-edge-colorings of P_10 after swapping edge 0=(0,1) with e2 in {8, 12}
def swapCol8A : Fin 15 → Fin 3 := ![0, 0, 1, 2, 1, 2, 1, 2, 2, 0, 0, 0, 1, 1, 2]
def swapCol8B : Fin 15 → Fin 3 := ![0, 0, 1, 0, 1, 2, 1, 2, 2, 2, 0, 2, 1, 1, 0]
def swapCol12A : Fin 15 → Fin 3 := ![0, 0, 1, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0, 0]
def swapCol12B : Fin 15 → Fin 3 := ![0, 0, 1, 0, 1, 2, 2, 2, 2, 2, 0, 0, 1, 1, 1]

def pSwappedEnd (e2 : Fin 15) (u2 v2 : Fin 10) (e : Fin 15) : Sym2 (Fin 10) :=
  if e = 0 then s(0, u2)
  else if e = e2 then s(1, v2)
  else s((pEdgeEnds e).1, (pEdgeEnds e).2)

def checkSwap3EC (e2 : Fin 15) (u2 v2 : Fin 10) (col : Fin 15 → Fin 3) : Bool :=
  (List.finRange 10).all (fun v =>
    (List.finRange 3).all (fun c =>
      (List.finRange 15).any (fun e =>
        decide (v ∈ pSwappedEnd e2 u2 v2 e) && col e == c)))

lemma swapCols_valid :
    checkSwap3EC 8 3 8 swapCol8A = true ∧
    checkSwap3EC 8 8 3 swapCol8B = true ∧
    checkSwap3EC 12 7 9 swapCol12A = true ∧
    checkSwap3EC 12 9 7 swapCol12B = true := by
  decide +kernel

lemma pBadPair_zero_cases (e2 : Fin 15) (h : pBadPair 0 e2 = true) : e2 = 8 ∨ e2 = 12 := by
  revert e2 h; decide +kernel

-- Map any oriented edge (u1, v1) of P_10 to (0, 1) via starPermFn!
lemma pAut_oriented_edge (e1 : Fin 15) (u1 v1 : Fin 10)
    (he1 : s((pEdgeEnds e1).1, (pEdgeEnds e1).2) = s(u1, v1)) :
    ∃ (fv : Fin 10 ≃ Fin 10) (fe : Fin 15 ≃ Fin 15),
      fv u1 = 0 ∧ fv v1 = 1 ∧ fe e1 = 0 ∧
      (∀ e : Fin 15, s((pEdgeEnds (fe e)).1, (pEdgeEnds (fe e)).2) =
        s(fv (pEdgeEnds e).1, fv (pEdgeEnds e).2)) ∧
      (∀ x y : Fin 15, pBadPair (fe x) (fe y) = pBadPair x y) := by
  have hmem : e1 ∈ pStar u1 := by
    rw [pStar_iff_ends]
    have hu : u1 ∈ s((pEdgeEnds e1).1, (pEdgeEnds e1).2) := by rw [he1]; simp
    rw [Sym2.mem_iff] at hu
    exact hu.imp Eq.symm Eq.symm
  have hex : ∀ w : Fin 10, ∀ e : Fin 15, e ∈ pStar w →
      ∃ p : Fin 6, (perm3 p (pStarTriple w)).1 = e := by
    intro w e he
    have htri := pStar_eq_triple w
    dsimp only at htri
    rw [htri, mem_insert, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩
  obtain ⟨p, hp⟩ := hex u1 e1 hmem
  have hall := star_to_zero_all u1 p
  obtain ⟨fv, fe, hfv, _, hfe, _, hends⟩ := starPerm_equiv u1 p
  have hfu1 : fv u1 = 0 := by rw [hfv]; exact hall.1
  have hfe1 : fe e1 = 0 := by rw [hfe, ← hp]; exact hall.2.1
  have huv_ne : u1 ≠ v1 := by
    have hne : ∀ e : Fin 15, (pEdgeEnds e).1 ≠ (pEdgeEnds e).2 := by decide +kernel
    have hne1 := hne e1
    rw [Sym2.eq_iff] at he1
    rcases he1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact fun h => hne1 (h1.trans (h.trans h2.symm))
    · exact fun h => hne1 (h1.trans (h.symm.trans h2.symm))
  have hfv1 : fv v1 = 1 := by
    have h0 := hends e1
    rw [hfe1] at h0
    have h1 : s(fv (pEdgeEnds e1).1, fv (pEdgeEnds e1).2) = s(fv u1, fv v1) := by
      have := congrArg (Sym2.map fv) he1
      simpa [Sym2.map_mk] using this
    rw [h1, hfu1] at h0
    change s((0 : Fin 10), (1 : Fin 10)) = s(0, fv v1) at h0
    rw [Sym2.eq_iff] at h0
    rcases h0 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h.symm
    · exact absurd (fv.injective (hfu1.trans h)) huv_ne
  refine ⟨fv, fe, hfu1, hfv1, hfe1, hends, fun x y => pBadPair_preserved_of_iso fv fe hends x y⟩

/- ### Part 1b: Additional Petersen Combinatorics for 16-Vertex 4-Cycle Lifting -/

lemma pBadPair_symm (x y : Fin 15) : pBadPair x y = pBadPair y x := by
  revert x y; decide

lemma pGood_self (x : Fin 15) : pBadPair x x = false := by
  revert x; decide

lemma pGood_of_same_star (w : Fin 10) (x y : Fin 15) (hx : x ∈ pStar w) (hy : y ∈ pStar w) :
    pBadPair x y = false := by
  revert w x y; decide

lemma pGood_exists_adj_edge (x z : Fin 15) :
    ∃ (w : Fin 10) (a b : Fin 15),
      ({z, a, b} : Finset (Fin 15)) = pStar w ∧ z ≠ a ∧ z ≠ b ∧ a ≠ b ∧ pBadPair x a = false := by
  have hex : ∀ x z : Fin 15, ∃ w : Fin 10, ∃ p : Fin 6,
      (perm3 p (pStarTriple w)).1 = z ∧ pBadPair x (perm3 p (pStarTriple w)).2.1 = false := by
    decide +kernel
  have ht_dist : ∀ w : Fin 10, ∀ p : Fin 6,
      let t := perm3 p (pStarTriple w)
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      ({t.1, t.2.1, t.2.2} : Finset (Fin 15)) = pStar w := by
    intro w p
    have hd : ∀ w : Fin 10, ∀ p : Fin 6,
        let t := perm3 p (pStarTriple w)
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ tripleMask t.1 t.2.1 t.2.2 = pStarMask w := by
      decide +kernel
    obtain ⟨h1, h2, h3, hm⟩ := hd w p
    exact ⟨h1, h2, h3, triple_eq_pStar_of_mask w _ _ _ hm⟩
  obtain ⟨w, p, hz, hgood⟩ := hex x z
  obtain ⟨h1, h2, h3, hset⟩ := ht_dist w p
  refine ⟨w, (perm3 p (pStarTriple w)).2.1, (perm3 p (pStarTriple w)).2.2, ?_, ?_, ?_, h3, hgood⟩
  · rw [← hz]; exact hset
  · rw [← hz]; exact h1
  · rw [← hz]; exact h2

lemma pAut_ordered_star_to_zero (w1 : Fin 10) (a1 b1 c1 : Fin 15)
    (ha1 : a1 ∈ pStar w1) (hb1 : b1 ∈ pStar w1) (hc1 : c1 ∈ pStar w1)
    (h12 : a1 ≠ b1) (h13 : a1 ≠ c1) (h23 : b1 ≠ c1) :
    ∃ (fv : Fin 10 ≃ Fin 10) (fe : Fin 15 ≃ Fin 15),
      fv w1 = 0 ∧ fe a1 = 0 ∧ fe b1 = 4 ∧ fe c1 = 5 ∧
      (∀ e : Fin 15, s((pEdgeEnds (fe e)).1, (pEdgeEnds (fe e)).2) =
        s(fv (pEdgeEnds e).1, fv (pEdgeEnds e).2)) ∧
      (∀ x y : Fin 15, pBadPair (fe x) (fe y) = pBadPair x y) := by
  obtain ⟨p, hp⟩ := ordered_star_mem_perm3 w1 a1 b1 c1 ha1 hb1 hc1 h12 h13 h23
  have hall := star_to_zero_all w1 p
  obtain ⟨fv, fe, hfv, _, hfe, _, hends⟩ := starPerm_equiv w1 p
  refine ⟨fv, fe, ?_, ?_, ?_, ?_, hends, fun x y => pBadPair_preserved_of_iso fv fe hends x y⟩
  · rw [hfv]; exact hall.1
  · rw [hfe, show a1 = (perm3 p (pStarTriple w1)).1 by rw [hp]]; exact hall.2.1
  · rw [hfe, show b1 = (perm3 p (pStarTriple w1)).2.1 by rw [hp]]; exact hall.2.2.1
  · rw [hfe, show c1 = (perm3 p (pStarTriple w1)).2.2 by rw [hp]]; exact hall.2.2.2.1

def triSwapCol8A : Fin 18 → Fin 3 := ![0, 1, 0, 1, 0, 0, 2, 2, 1, 2, 1, 0, 0, 2, 1, 1, 2, 2]
def triSwapCol8B : Fin 18 → Fin 3 := ![0, 1, 0, 1, 0, 0, 2, 2, 2, 2, 1, 0, 0, 2, 1, 2, 1, 1]
def triSwapCol12A : Fin 18 → Fin 3 := ![0, 1, 0, 1, 0, 2, 2, 2, 2, 2, 0, 0, 0, 1, 1, 2, 1, 1]
def triSwapCol12B : Fin 18 → Fin 3 := ![0, 1, 0, 1, 0, 2, 2, 2, 2, 2, 1, 1, 0, 0, 0, 2, 1, 1]

def pTriSwappedEnd (x : Fin 15) (u2 v2 : Fin 12) (e : Fin 18) : Sym2 (Fin 12) :=
  if e.1 = 17 then s(10, u2)
  else if e.1 = x.1 then s(11, v2)
  else if e.1 = 0 then s(0, 1)
  else if e.1 = 4 then s(10, 4)
  else if e.1 = 5 then s(11, 5)
  else if e.1 = 15 then s(0, 10)
  else if e.1 = 16 then s(0, 11)
  else if h : e.1 < 15 then
    let p := pEdgeEnds ⟨e.1, h⟩
    s(⟨p.1.1, by omega⟩, ⟨p.2.1, by omega⟩)
  else s(0, 0)

def checkTriSwap3EC (x : Fin 15) (u2 v2 : Fin 12) (col : Fin 18 → Fin 3) : Bool :=
  (List.finRange 12).all fun v =>
    (List.finRange 3).all fun c =>
      (List.finRange 18).any fun e =>
        decide (v ∈ pTriSwappedEnd x u2 v2 e) && (col e == c)

lemma triSwapCols_valid :
    checkTriSwap3EC 8 3 8 triSwapCol8A = true ∧
    checkTriSwap3EC 8 8 3 triSwapCol8B = true ∧
    checkTriSwap3EC 12 7 9 triSwapCol12A = true ∧
    checkTriSwap3EC 12 9 7 triSwapCol12B = true := by
  decide +kernel


/- ### Part 2: Loopless Multigraphs, Cuts & Surgeries -/

structure MGraph (V E : Type) where
  ends : E → Sym2 V
  loopless : ∀ e, ¬ (ends e).IsDiag

def incEdges {V E : Type} [Fintype E] [DecidableEq V] (M : MGraph V E) (v : V) : Finset E :=
  Finset.univ.filter (fun e => v ∈ M.ends e)

def mdeg {V E : Type} [Fintype E] [DecidableEq V] (M : MGraph V E) (v : V) : ℕ :=
  (incEdges M v).card

def cutEdges {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (M : MGraph V E) (S : Finset V) : Finset E :=
  Finset.univ.filter (fun e => (∃ u ∈ S, u ∈ M.ends e) ∧ (∃ v ∈ Sᶜ, v ∈ M.ends e))

def NoOneCut {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (M : MGraph V E) : Prop :=
  ∀ S : Finset V, (cutEdges M S).card ≠ 1

def IsCubic {V E : Type} [Fintype E] [DecidableEq V] (M : MGraph V E) : Prop :=
  ∀ v : V, mdeg M v = 3

def Has3EC {V E : Type} [Fintype E] [DecidableEq V] (M : MGraph V E) : Prop :=
  ∃ c : E → Fin 3, ∀ v : V, (incEdges M v).image c = Finset.univ

def HasPetCol {V E : Type} [Fintype E] [DecidableEq V] (M : MGraph V E) : Prop :=
  ∃ φ : E → Fin 15, ∀ v : V, ∃ w : Fin 10, (incEdges M v).image φ = pStar w

def HasPetPullback {V E : Type} [Fintype E] [DecidableEq V] (M : MGraph V E) : Prop :=
  ∃ φ : E → Fin 15, ∀ K : Finset (Fin 15),
    (∀ w : Fin 10, Even (K ∩ pStar w).card) →
    ∀ v : V, Even ((incEdges M v).filter (fun e => φ e ∈ K)).card

lemma ends_eq_pair {V E : Type} (M : MGraph V E) (e : E) :
    ∃ u v : V, u ≠ v ∧ M.ends e = s(u, v) := by
  have hloop := M.loopless e
  induction h : M.ends e using Sym2.ind with
  | _ u v =>
    refine ⟨u, v, ?_, rfl⟩
    intro huv
    subst huv
    exact hloop (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)

lemma ends_eq_of_mem {V E : Type} (M : MGraph V E) {e : E} {u : V} (hu : u ∈ M.ends e) :
    ∃ v : V, v ≠ u ∧ M.ends e = s(u, v) := by
  obtain ⟨a, b, hab, he⟩ := ends_eq_pair M e
  rw [he, Sym2.mem_iff] at hu
  rcases hu with rfl | rfl
  · exact ⟨b, hab.symm, he⟩
  · exact ⟨a, hab, by rw [he, Sym2.eq_swap]⟩

lemma mem_cutEdges_iff {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (M : MGraph V E) (S : Finset V) (e : E) :
    e ∈ cutEdges M S ↔ ∃ u ∈ S, ∃ v ∉ S, M.ends e = s(u, v) := by
  simp only [cutEdges, mem_filter, mem_univ, true_and, mem_compl]
  constructor
  · rintro ⟨⟨u, huS, hu⟩, ⟨v, hvS, hv⟩⟩
    obtain ⟨a, b, _, he⟩ := ends_eq_pair M e
    rw [he, Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd huS hvS
    · exact ⟨u, huS, v, hvS, he⟩
    · exact ⟨u, huS, v, hvS, by rw [he, Sym2.eq_swap]⟩
    · exact absurd huS hvS
  · rintro ⟨u, huS, v, hvS, he⟩
    exact ⟨⟨u, huS, by rw [he]; simp⟩, ⟨v, hvS, by rw [he]; simp⟩⟩

lemma cutEdges_compl {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (M : MGraph V E) (S : Finset V) :
    cutEdges M Sᶜ = cutEdges M S := by
  ext e
  simp only [mem_cutEdges_iff, mem_compl]
  constructor
  · rintro ⟨u, hu, v, hv, he⟩
    exact ⟨v, by tauto, u, hu, by rw [he, Sym2.eq_swap]⟩
  · rintro ⟨u, hu, v, hv, he⟩
    exact ⟨v, hv, u, by tauto, by rw [he, Sym2.eq_swap]⟩

lemma hasPetCol_of_has3EC {V E : Type} [Fintype E] [DecidableEq V]
    (M : MGraph V E) (h : Has3EC M) : HasPetCol M := by
  obtain ⟨c, hc⟩ := h
  let f : Fin 3 → Fin 15 := ![0, 4, 5]
  refine ⟨f ∘ c, fun v => ⟨0, ?_⟩⟩
  rw [← Finset.image_image, hc v]
  decide

lemma hasPetPullback_of_hasPetCol {V E : Type} [Fintype E] [DecidableEq V]
    (M : MGraph V E) (hcub : IsCubic M) (h : HasPetCol M) :
    HasPetPullback M := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ, fun K hK v => ?_⟩
  obtain ⟨w, hw⟩ := hφ v
  have hcard : ((incEdges M v).image φ).card = (incEdges M v).card := by
    rw [hw, card_pStar w, ← mdeg, hcub v]
  have hinj : Set.InjOn φ (incEdges M v : Set E) := Finset.injOn_of_card_image_eq hcard
  have hfilt_img : ((incEdges M v).filter (fun e => φ e ∈ K)).image φ = K ∩ pStar w := by
    ext x
    simp only [mem_image, mem_filter, mem_inter]
    constructor
    · rintro ⟨e, ⟨he, heK⟩, rfl⟩
      exact ⟨heK, hw ▸ mem_image_of_mem φ he⟩
    · rintro ⟨hxK, hxw⟩
      rw [← hw, mem_image] at hxw
      obtain ⟨e, he, rfl⟩ := hxw
      exact ⟨e, ⟨he, hxK⟩, rfl⟩
  have hinj' : Set.InjOn φ (((incEdges M v).filter (fun e => φ e ∈ K)) : Set E) :=
    hinj.mono (by intro e he; exact (mem_filter.mp he).1)
  have hce : ((incEdges M v).filter (fun e => φ e ∈ K)).card = (K ∩ pStar w).card := by
    rw [← hfilt_img, Finset.card_image_of_injOn hinj']
  rw [hce]
  exact hK w

lemma even_filter_of_eq_on_two {α : Type} [DecidableEq α] {s : Finset α} {e1 e2 : α}
    (hs : s = {e1, e2}) (hne : e1 ≠ e2) {P : α → Prop} [DecidablePred P] (hP : P e1 ↔ P e2) :
    Even (s.filter P).card := by
  rw [hs]
  by_cases h1 : P e1
  · have h2 : P e2 := hP.mp h1
    have hf : ({e1, e2} : Finset α).filter P = {e1, e2} := by
      ext x; simp only [mem_filter, mem_insert, mem_singleton]; constructor
      · exact fun h => h.1
      · rintro (rfl | rfl) <;> exact ⟨by simp, by assumption⟩
    rw [hf, card_pair hne]; exact ⟨1, rfl⟩
  · have h2 : ¬ P e2 := fun h => h1 (hP.mpr h)
    have hf : ({e1, e2} : Finset α).filter P = ∅ := by
      ext x; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨rfl | rfl, hx⟩ <;> contradiction
    rw [hf, card_empty]; exact ⟨0, rfl⟩

lemma even_card_of_isCubic {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (M : MGraph V E) (hcub : IsCubic M) : Even (Fintype.card V) := by
  have hsum : ∑ v : V, mdeg M v = 2 * Fintype.card E := by
    simp only [mdeg, incEdges, card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    have h2 : ∀ e : E, (∑ v : V, if v ∈ M.ends e then (1 : ℕ) else 0) = 2 := by
      intro e
      obtain ⟨u, w, huw, he⟩ := ends_eq_pair M e
      rw [← Finset.sum_filter]
      have hf : (Finset.univ.filter (fun v : V => v ∈ M.ends e)) = {u, w} := by
        ext v; simp [he, Sym2.mem_iff]
      rw [hf, Finset.sum_const, card_pair huw, smul_eq_mul, mul_one]
    simp only [h2, Finset.sum_const, card_univ, smul_eq_mul, mul_comm]
  have h3 : ∑ v : V, mdeg M v = 3 * Fintype.card V := by
    calc ∑ v : V, mdeg M v = ∑ _v : V, 3 := Finset.sum_congr rfl (fun v _ => hcub v)
      _ = 3 * Fintype.card V := by rw [Finset.sum_const, card_univ, smul_eq_mul, mul_comm]
  rw [Nat.even_iff]
  omega

lemma has3EC_of_card_zero {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (M : MGraph V E) (h0 : Fintype.card V = 0) : Has3EC M := by
  refine ⟨fun _ => 0, fun v => ?_⟩
  exact absurd (Fintype.card_pos_iff.mpr ⟨v⟩) (by omega)

lemma has3EC_of_card_two {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : MGraph V E) (hcub : IsCubic M) (h2 : Fintype.card V = 2) :
    Has3EC M := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u⟩ := hne
  have hcu : (incEdges M u).card = 3 := hcub u
  have heq : ∀ v : V, incEdges M v = incEdges M u := by
    intro v
    by_cases huv : v = u
    · subst huv; rfl
    · have huniv : ({u, v} : Finset V) = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [card_univ, h2, card_pair (Ne.symm huv)]
      ext e
      simp only [incEdges, mem_filter, mem_univ, true_and]
      obtain ⟨a, b, hab, he⟩ := ends_eq_pair M e
      have ha : a ∈ ({u, v} : Finset V) := huniv.symm ▸ mem_univ a
      have hb : b ∈ ({u, v} : Finset V) := huniv.symm ▸ mem_univ b
      simp only [mem_insert, mem_singleton] at ha hb
      rw [he, Sym2.mem_iff, Sym2.mem_iff]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact absurd rfl hab | simp
  obtain ⟨e1, e2, e3, h12, h13, h23, hset⟩ := Finset.card_eq_three.mp hcu
  refine ⟨fun e => if e = e1 then 0 else if e = e2 then 1 else 2, fun v => ?_⟩
  rw [heq v, hset]
  ext c
  simp only [mem_image, mem_insert, mem_singleton, mem_univ, iff_true]
  fin_cases c
  · exact ⟨e1, Or.inl rfl, by simp⟩
  · exact ⟨e2, Or.inr (Or.inl rfl), by simp [h12.symm]⟩
  · exact ⟨e3, Or.inr (Or.inr rfl), by simp [h13.symm, h23.symm]⟩

lemma has3EC_of_card_four_simple {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : MGraph V E) (hcub : IsCubic M)
    (hsimp : ∀ e1 e2 : E, M.ends e1 = M.ends e2 → e1 = e2)
    (h4 : Fintype.card V = 4) : Has3EC M := by
  let eqv : V ≃ Fin 4 := Fintype.equivFinOfCardEq h4
  let colFin4 : Sym2 (Fin 4) → Fin 3 := fun s =>
    if s = s(0, 1) ∨ s = s(2, 3) then 0
    else if s = s(0, 2) ∨ s = s(1, 3) then 1
    else 2
  refine ⟨fun e => colFin4 (Sym2.map eqv (M.ends e)), fun v => ?_⟩
  have hcomplete : ∀ x : V, x ≠ v → ∃ e ∈ incEdges M v, M.ends e = s(v, x) := by
    let f : E → V := fun e => if h : v ∈ M.ends e then (ends_eq_of_mem M h).choose else v
    let nbrs : Finset V := (incEdges M v).image f
    have hsub : nbrs ⊆ Finset.univ.erase v := by
      intro x hx
      rw [mem_image] at hx
      obtain ⟨e, he, rfl⟩ := hx
      have hv : v ∈ M.ends e := (mem_filter.mp he).2
      dsimp only [f]
      rw [dif_pos hv]
      exact mem_erase.mpr ⟨(ends_eq_of_mem M hv).choose_spec.1, mem_univ _⟩
    have hinj : Set.InjOn f (incEdges M v : Set E) := by
      intro e1 he1 e2 he2 hEq
      have hv1 : v ∈ M.ends e1 := (mem_filter.mp he1).2
      have hv2 : v ∈ M.ends e2 := (mem_filter.mp he2).2
      dsimp only [f] at hEq
      rw [dif_pos hv1, dif_pos hv2] at hEq
      apply hsimp
      rw [(ends_eq_of_mem M hv1).choose_spec.2, (ends_eq_of_mem M hv2).choose_spec.2, hEq]
    have hcard : nbrs.card = (Finset.univ.erase v).card := by
      rw [Finset.card_image_of_injOn hinj, ← mdeg, hcub v, card_erase_of_mem (mem_univ v),
        card_univ, h4]
    have heq_set : nbrs = Finset.univ.erase v := Finset.eq_of_subset_of_card_le hsub hcard.ge
    intro x hxv
    have hx : x ∈ nbrs := heq_set ▸ mem_erase.mpr ⟨hxv, mem_univ x⟩
    rw [mem_image] at hx
    obtain ⟨e, he, rfl⟩ := hx
    have hv : v ∈ M.ends e := (mem_filter.mp he).2
    dsimp only [f]
    rw [dif_pos hv]
    exact ⟨e, he, (ends_eq_of_mem M hv).choose_spec.2⟩
  ext c
  simp only [mem_image, mem_univ, iff_true]
  have hfin : ∀ a : Fin 4, ∀ c' : Fin 3, ∃ b : Fin 4, b ≠ a ∧ colFin4 s(a, b) = c' := by
    decide
  obtain ⟨b, hba, hcb⟩ := hfin (eqv v) c
  have hne : eqv.symm b ≠ v := fun h => hba (by rw [← h, eqv.apply_symm_apply])
  obtain ⟨e, he, hend⟩ := hcomplete (eqv.symm b) hne
  refine ⟨e, he, ?_⟩
  rw [hend, Sym2.map_mk, eqv.apply_symm_apply]
  exact hcb

end PetH2

namespace PetH2

open Finset

/- ### Part 2b: 0-Cut, 2-Cut, 3-Cut, Parallel-Edge, and Triangle Surgeries -/

/-- Helper: endpoints of an edge not in `cutEdges M S` stay on the same side of `S`. -/
lemma endpoints_same_side {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (M : MGraph V E) (S : Finset V) {e : E} (hnot : e ∉ cutEdges M S) {u v : V}
    (he : M.ends e = s(u, v)) : (u ∈ S ↔ v ∈ S) := by
  constructor
  · intro hu
    by_contra hv
    exact hnot ((mem_cutEdges_iff M S e).mpr ⟨u, hu, v, hv, he⟩)
  · intro hv
    by_contra hu
    exact hnot ((mem_cutEdges_iff M S e).mpr ⟨v, hv, u, hu, by rw [he, Sym2.eq_swap]⟩)

/-- Lift an unordered pair `s : Sym2 V` whose elements satisfy `P` to `Sym2 {v // P v}`. -/
noncomputable def liftSym2 {V : Type} {P : V → Prop} {s : Sym2 V} (h : ∀ v ∈ s, P v) :
    Sym2 {v : V // P v} := by
  classical
  have hex : ∃ a b : V, s = s(a, b) := by
    induction s using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
  let a := hex.choose
  let b := hex.choose_spec.choose
  have hab : s = s(a, b) := hex.choose_spec.choose_spec
  exact s(⟨a, h a (hab ▸ Sym2.mem_mk_left a b)⟩, ⟨b, h b (hab ▸ Sym2.mem_mk_right a b)⟩)

lemma map_val_liftSym2 {V : Type} {P : V → Prop} {s : Sym2 V} (h : ∀ v ∈ s, P v) :
    Sym2.map Subtype.val (liftSym2 h) = s := by
  classical
  unfold liftSym2
  simp only [Sym2.map_mk]
  have hex : ∃ a b : V, s = s(a, b) := by
    induction s using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
  exact hex.choose_spec.choose_spec.symm

lemma mem_liftSym2 {V : Type} {P : V → Prop} {s : Sym2 V} (h : ∀ v ∈ s, P v)
    (x : {v : V // P v}) : x ∈ liftSym2 h ↔ x.1 ∈ s := by
  have hm := map_val_liftSym2 h
  constructor
  · intro hx
    rw [← hm]
    exact Sym2.mem_map.mpr ⟨x, hx, rfl⟩
  · intro hx
    rw [← hm, Sym2.mem_map] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    exact Subtype.ext hyx ▸ hy

lemma not_isDiag_liftSym2 {V : Type} {P : V → Prop} {s : Sym2 V} (h : ∀ v ∈ s, P v)
    (hnd : ¬ s.IsDiag) : ¬ (liftSym2 h).IsDiag := by
  intro hd
  apply hnd
  rw [← map_val_liftSym2 h]
  induction hq : liftSym2 h using Sym2.ind with
  | _ x y =>
    rw [hq, Sym2.mk_isDiag_iff] at hd
    rw [Sym2.map_mk, Sym2.mk_isDiag_iff, hd]

lemma sym2_eq_of_mem_mem {V : Type} {s : Sym2 V} {u v : V} (huv : u ≠ v)
    (hu : u ∈ s) (hv : v ∈ s) : s = s(u, v) := by
  induction s using Sym2.ind with
  | _ a b =>
    rw [Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl huv

/-- Restrict a multigraph to a side `S` when `cutEdges M S = ∅`. -/
noncomputable def restrictZeroCut {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (S : Finset V) (h0 : cutEdges M S = ∅) :
    MGraph {v : V // v ∈ S} {e : E // ∃ u ∈ S, u ∈ M.ends e} where
  ends e := liftSym2 (P := fun v => v ∈ S) (s := M.ends e.1) (by
    intro w hw
    obtain ⟨u, huS, hu⟩ := e.2
    obtain ⟨a, b, _, hab⟩ := ends_eq_pair M e.1
    have hsame := endpoints_same_side M S (by rw [h0]; simp) hab
    rw [hab, Sym2.mem_iff] at hu hw
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;> tauto)
  loopless e := not_isDiag_liftSym2 _ (M.loopless e.1)

lemma mem_restrictZeroCut_ends {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (S : Finset V) (h0 : cutEdges M S = ∅)
    (e : {e : E // ∃ u ∈ S, u ∈ M.ends e}) (v : {v : V // v ∈ S}) :
    v ∈ (restrictZeroCut M S h0).ends e ↔ v.1 ∈ M.ends e.1 := by
  dsimp only [restrictZeroCut]
  exact mem_liftSym2 _ v

lemma restrictZeroCut_props {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (S : Finset V) (h0 : cutEdges M S = ∅)
    (hcub : IsCubic M) (hno1 : NoOneCut M) :
    IsCubic (restrictZeroCut M S h0) ∧ NoOneCut (restrictZeroCut M S h0) := by
  constructor
  · intro v
    unfold mdeg
    have hcard : (incEdges (restrictZeroCut M S h0) v).card = (incEdges M v.1).card := by
      apply Finset.card_bij (fun e _ => e.1)
      · intro e he
        rw [incEdges, mem_filter] at he ⊢
        exact ⟨mem_univ _, (mem_restrictZeroCut_ends M S h0 e v).mp he.2⟩
      · intro e1 _ e2 _ h; exact Subtype.ext h
      · intro e he
        rw [incEdges, mem_filter] at he
        refine ⟨⟨e, ⟨v.1, v.2, he.2⟩⟩, ?_, rfl⟩
        rw [incEdges, mem_filter]
        exact ⟨mem_univ _, (mem_restrictZeroCut_ends M S h0 _ v).mpr he.2⟩
    rw [hcard]
    exact hcub v.1
  · intro T
    let T' : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hcard : (cutEdges (restrictZeroCut M S h0) T).card = (cutEdges M T').card := by
      apply Finset.card_bij (fun e _ => e.1)
      · intro e he
        rw [mem_cutEdges_iff] at he ⊢
        obtain ⟨u, huT, v, hvT, hend⟩ := he
        have huM : u.1 ∈ M.ends e.1 := (mem_restrictZeroCut_ends M S h0 e u).mp (by rw [hend]; simp)
        have hvM : v.1 ∈ M.ends e.1 := (mem_restrictZeroCut_ends M S h0 e v).mp (by rw [hend]; simp)
        have huv : u.1 ≠ v.1 := fun h => hvT (Subtype.ext h ▸ huT)
        have heM : M.ends e.1 = s(u.1, v.1) := sym2_eq_of_mem_mem huv huM hvM
        refine ⟨u.1, mem_map.mpr ⟨u, huT, rfl⟩, v.1, ?_, heM⟩
        intro hv'
        rw [mem_map] at hv'
        obtain ⟨w, hwT, hwu⟩ := hv'
        exact hvT (Subtype.ext hwu ▸ hwT)
      · intro e1 _ e2 _ h; exact Subtype.ext h
      · intro e he
        rw [mem_cutEdges_iff] at he
        obtain ⟨u, huT', v, hvT', heM⟩ := he
        rw [mem_map] at huT'
        obtain ⟨u0, hu0T, rfl⟩ := huT'
        have hvS : v ∈ S := (endpoints_same_side M S (by rw [h0]; simp) heM).mp u0.2
        let v0 : {x : V // x ∈ S} := ⟨v, hvS⟩
        have hv0T : v0 ∉ T := fun h => hvT' (mem_map.mpr ⟨v0, h, rfl⟩)
        let e0 : {e : E // ∃ w ∈ S, w ∈ M.ends e} := ⟨e, u0.1, u0.2, by rw [heM]; simp⟩
        refine ⟨e0, ?_, rfl⟩
        rw [mem_cutEdges_iff]
        have hu1 : u0 ∈ (restrictZeroCut M S h0).ends e0 :=
          (mem_restrictZeroCut_ends M S h0 e0 u0).mpr (by rw [heM]; simp)
        have hv1 : v0 ∈ (restrictZeroCut M S h0).ends e0 :=
          (mem_restrictZeroCut_ends M S h0 e0 v0).mpr (by rw [heM]; exact Sym2.mem_mk_right _ _)
        have huv : u0 ≠ v0 := fun h => hv0T (h ▸ hu0T)
        exact ⟨u0, hu0T, v0, hv0T, sym2_eq_of_mem_mem huv hu1 hv1⟩
    rw [hcard]
    exact hno1 T'

lemma glue_zero_cut_3EC {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (S : Finset V) (h0 : cutEdges M S = ∅)
    (h1 : Has3EC (restrictZeroCut M S h0))
    (h2 : Has3EC (restrictZeroCut M Sᶜ (by rw [cutEdges_compl]; exact h0))) :
    Has3EC M := by
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  have h0c : cutEdges M Sᶜ = ∅ := by rw [cutEdges_compl]; exact h0
  let c : E → Fin 3 := fun e =>
    if h : ∃ u ∈ S, u ∈ M.ends e then c1 ⟨e, h⟩
    else
      have h' : ∃ u ∈ Sᶜ, u ∈ M.ends e := by
        obtain ⟨a, _, _, ha⟩ := ends_eq_pair M e
        refine ⟨a, mem_compl.mpr (fun haS => h ⟨a, haS, by rw [ha]; simp⟩), by rw [ha]; simp⟩
      c2 ⟨e, h'⟩
  refine ⟨c, fun v => ?_⟩
  by_cases hv : v ∈ S
  · have himg : (incEdges M v).image c = (incEdges (restrictZeroCut M S h0) ⟨v, hv⟩).image c1 := by
      ext x
      simp only [mem_image, incEdges, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨e, he, rfl⟩
        have hS : ∃ u ∈ S, u ∈ M.ends e := ⟨v, hv, he⟩
        refine ⟨⟨e, hS⟩, (mem_restrictZeroCut_ends M S h0 ⟨e, hS⟩ ⟨v, hv⟩).mpr he, ?_⟩
        simp [c, hS]
      · rintro ⟨e, he, rfl⟩
        have hvM : v ∈ M.ends e.1 := (mem_restrictZeroCut_ends M S h0 e ⟨v, hv⟩).mp he
        refine ⟨e.1, hvM, ?_⟩
        simp [c, e.2]
    rw [himg, hc1 ⟨v, hv⟩]
  · have hvc : v ∈ Sᶜ := mem_compl.mpr hv
    have himg : (incEdges M v).image c = (incEdges (restrictZeroCut M Sᶜ h0c) ⟨v, hvc⟩).image c2 := by
      ext x
      simp only [mem_image, incEdges, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨e, he, rfl⟩
        have hnotS : ¬ ∃ u ∈ S, u ∈ M.ends e := by
          rintro ⟨u, huS, hu⟩
          obtain ⟨a, b, _, hab⟩ := ends_eq_pair M e
          have hsame := endpoints_same_side M S (by rw [h0]; simp) hab
          rw [hab, Sym2.mem_iff] at hu he
          rcases hu with rfl | rfl <;> rcases he with rfl | rfl <;> tauto
        have hSc : ∃ u ∈ Sᶜ, u ∈ M.ends e := ⟨v, hvc, he⟩
        refine ⟨⟨e, hSc⟩, (mem_restrictZeroCut_ends M Sᶜ h0c ⟨e, hSc⟩ ⟨v, hvc⟩).mpr he, ?_⟩
        simp [c, hnotS]
      · rintro ⟨e, he, rfl⟩
        have hvM : v ∈ M.ends e.1 := (mem_restrictZeroCut_ends M Sᶜ h0c e ⟨v, hvc⟩).mp he
        have hnotS : ¬ ∃ u ∈ S, u ∈ M.ends e.1 := by
          rintro ⟨u, huS, hu⟩
          obtain ⟨a, b, _, hab⟩ := ends_eq_pair M e.1
          have hsame := endpoints_same_side M S (by rw [h0]; simp) hab
          rw [hab, Sym2.mem_iff] at hu hvM
          rcases hu with rfl | rfl <;> rcases hvM with rfl | rfl <;> tauto
        refine ⟨e.1, hvM, ?_⟩
        simp [c, hnotS]
    rw [himg, hc2 ⟨v, hvc⟩]

lemma glue_zero_cut_PetCol {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (S : Finset V) (h0 : cutEdges M S = ∅)
    (h1 : HasPetCol (restrictZeroCut M S h0))
    (h2 : HasPetCol (restrictZeroCut M Sᶜ (by rw [cutEdges_compl]; exact h0))) :
    HasPetCol M := by
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  have h0c : cutEdges M Sᶜ = ∅ := by rw [cutEdges_compl]; exact h0
  let c : E → Fin 15 := fun e =>
    if h : ∃ u ∈ S, u ∈ M.ends e then c1 ⟨e, h⟩
    else
      have h' : ∃ u ∈ Sᶜ, u ∈ M.ends e := by
        obtain ⟨a, _, _, ha⟩ := ends_eq_pair M e
        refine ⟨a, mem_compl.mpr (fun haS => h ⟨a, haS, by rw [ha]; simp⟩), by rw [ha]; simp⟩
      c2 ⟨e, h'⟩
  refine ⟨c, fun v => ?_⟩
  by_cases hv : v ∈ S
  · obtain ⟨w, hw⟩ := hc1 ⟨v, hv⟩
    refine ⟨w, ?_⟩
    rw [← hw]
    ext x
    simp only [mem_image, incEdges, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨e, he, rfl⟩
      have hS : ∃ u ∈ S, u ∈ M.ends e := ⟨v, hv, he⟩
      refine ⟨⟨e, hS⟩, (mem_restrictZeroCut_ends M S h0 ⟨e, hS⟩ ⟨v, hv⟩).mpr he, ?_⟩
      simp [c, hS]
    · rintro ⟨e, he, rfl⟩
      have hvM : v ∈ M.ends e.1 := (mem_restrictZeroCut_ends M S h0 e ⟨v, hv⟩).mp he
      refine ⟨e.1, hvM, ?_⟩
      simp [c, e.2]
  · have hvc : v ∈ Sᶜ := mem_compl.mpr hv
    obtain ⟨w, hw⟩ := hc2 ⟨v, hvc⟩
    refine ⟨w, ?_⟩
    rw [← hw]
    ext x
    simp only [mem_image, incEdges, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨e, he, rfl⟩
      have hnotS : ¬ ∃ u ∈ S, u ∈ M.ends e := by
        rintro ⟨u, huS, hu⟩
        obtain ⟨a, b, _, hab⟩ := ends_eq_pair M e
        have hsame := endpoints_same_side M S (by rw [h0]; simp) hab
        rw [hab, Sym2.mem_iff] at hu he
        rcases hu with rfl | rfl <;> rcases he with rfl | rfl <;> tauto
      have hSc : ∃ u ∈ Sᶜ, u ∈ M.ends e := ⟨v, hvc, he⟩
      refine ⟨⟨e, hSc⟩, (mem_restrictZeroCut_ends M Sᶜ h0c ⟨e, hSc⟩ ⟨v, hvc⟩).mpr he, ?_⟩
      simp [c, hnotS]
    · rintro ⟨e, he, rfl⟩
      have hvM : v ∈ M.ends e.1 := (mem_restrictZeroCut_ends M Sᶜ h0c e ⟨v, hvc⟩).mp he
      have hnotS : ¬ ∃ u ∈ S, u ∈ M.ends e.1 := by
        rintro ⟨u, huS, hu⟩
        obtain ⟨a, b, _, hab⟩ := ends_eq_pair M e.1
        have hsame := endpoints_same_side M S (by rw [h0]; simp) hab
        rw [hab, Sym2.mem_iff] at hu hvM
        rcases hu with rfl | rfl <;> rcases hvM with rfl | rfl <;> tauto
      refine ⟨e.1, hvM, ?_⟩
      simp [c, hnotS]

-- Helper: a 2-edge-cut in a cubic bridgeless multigraph has distinct endpoints on both sides!
lemma two_cut_distinct_ends {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (hcub : IsCubic M) (hno1 : NoOneCut M) (S : Finset V)
    {e1 e2 : E} (hne : e1 ≠ e2) (hcut : cutEdges M S = {e1, e2})
    {u1 u2 v1 v2 : V} (hu1 : u1 ∈ S) (hu2 : u2 ∈ S) (hv1 : v1 ∉ S) (hv2 : v2 ∉ S)
    (he1 : M.ends e1 = s(u1, v1)) (he2 : M.ends e2 = s(u2, v2)) :
    u1 ≠ u2 ∧ v1 ≠ v2 := by
  have half : ∀ (A : Finset V) (a1 a2 b1 b2 : V),
      cutEdges M A = {e1, e2} → a1 ∈ A → a2 ∈ A → b1 ∉ A → b2 ∉ A →
      M.ends e1 = s(a1, b1) → M.ends e2 = s(a2, b2) → a1 ≠ a2 := by
    intro A a1 a2 b1 b2 hA ha1 ha2 hb1 hb2 hE1 hE2 heq
    subst heq
    have h1in : e1 ∈ incEdges M a1 := mem_filter.mpr ⟨mem_univ _, by rw [hE1]; simp⟩
    have h2in : e2 ∈ incEdges M a1 := mem_filter.mpr ⟨mem_univ _, by rw [hE2]; simp⟩
    have hcard : ((incEdges M a1).erase e1 |>.erase e2).card = 1 := by
      have h2m : e2 ∈ (incEdges M a1).erase e1 := mem_erase.mpr ⟨hne.symm, h2in⟩
      rw [card_erase_of_mem h2m, card_erase_of_mem h1in]
      have h3 : (incEdges M a1).card = 3 := hcub a1
      omega
    obtain ⟨e3, he3_eq⟩ := Finset.card_eq_one.mp hcard
    have he3_mem : e3 ∈ ((incEdges M a1).erase e1).erase e2 := by rw [he3_eq]; simp
    have he3_ne2 : e3 ≠ e2 := (mem_erase.mp he3_mem).1
    have he3_ne1 : e3 ≠ e1 := (mem_erase.mp (mem_erase.mp he3_mem).2).1
    have he3_inc : e3 ∈ incEdges M a1 := (mem_erase.mp (mem_erase.mp he3_mem).2).2
    have hcut_erase : cutEdges M (A.erase a1) = {e3} := by
      ext e
      rw [mem_cutEdges_iff, mem_singleton]
      constructor
      · rintro ⟨x, hx, y, hy, hend⟩
        have hxA : x ∈ A := (mem_erase.mp hx).2
        have hxa : x ≠ a1 := (mem_erase.mp hx).1
        by_cases hyA : y ∈ A
        · have hya : y = a1 := by
            by_contra h
            exact hy (mem_erase.mpr ⟨h, hyA⟩)
          subst y
          have heinc : e ∈ incEdges M a1 := mem_filter.mpr ⟨mem_univ _, by rw [hend]; simp⟩
          have he_ne1 : e ≠ e1 := by
            intro h; subst h
            have : x ∈ s(a1, b1) := by rw [← hE1, hend]; simp
            rw [Sym2.mem_iff] at this
            rcases this with rfl | rfl
            · exact hxa rfl
            · exact hb1 hxA
          have he_ne2 : e ≠ e2 := by
            intro h; subst h
            have : x ∈ s(a1, b2) := by rw [← hE2, hend]; simp
            rw [Sym2.mem_iff] at this
            rcases this with rfl | rfl
            · exact hxa rfl
            · exact hb2 hxA
          have hmem : e ∈ ((incEdges M a1).erase e1).erase e2 :=
            mem_erase.mpr ⟨he_ne2, mem_erase.mpr ⟨he_ne1, heinc⟩⟩
          rw [he3_eq, mem_singleton] at hmem
          exact hmem
        · have hcut_e : e ∈ cutEdges M A := (mem_cutEdges_iff M A e).mpr ⟨x, hxA, y, hyA, hend⟩
          rw [hA, mem_insert, mem_singleton] at hcut_e
          rcases hcut_e with rfl | rfl
          · have : x ∈ s(a1, b1) := by rw [← hE1, hend]; simp
            rw [Sym2.mem_iff] at this
            rcases this with rfl | rfl
            · exact absurd rfl hxa
            · exact absurd hxA hb1
          · have : x ∈ s(a1, b2) := by rw [← hE2, hend]; simp
            rw [Sym2.mem_iff] at this
            rcases this with rfl | rfl
            · exact absurd rfl hxa
            · exact absurd hxA hb2
      · intro he; subst e
        have ha1_e3 : a1 ∈ M.ends e3 := (mem_filter.mp he3_inc).2
        obtain ⟨z, hza, hz_eq⟩ := ends_eq_of_mem M ha1_e3
        have hzA : z ∈ A := by
          by_contra hznot
          have hmem : e3 ∈ cutEdges M A := (mem_cutEdges_iff M A e3).mpr ⟨a1, ha1, z, hznot, hz_eq⟩
          rw [hA, mem_insert, mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact he3_ne1 rfl
          · exact he3_ne2 rfl
        exact ⟨z, mem_erase.mpr ⟨hza, hzA⟩, a1, notMem_erase a1 A, by rw [hz_eq, Sym2.eq_swap]⟩
    exact hno1 (A.erase a1) (by rw [hcut_erase, card_singleton])
  refine ⟨half S u1 u2 v1 v2 hcut hu1 hu2 hv1 hv2 he1 he2,
    half Sᶜ v1 v2 u1 u2 (by rw [cutEdges_compl]; exact hcut)
      (mem_compl.mpr hv1) (mem_compl.mpr hv2) (by simpa using hu1) (by simpa using hu2)
      (by rw [he1, Sym2.eq_swap]) (by rw [he2, Sym2.eq_swap])⟩

end PetH2

namespace PetH2

open Finset

/- ### Part 2c: 2-Cut Split, 3-Cut Contraction, Parallel-Edge & Triangle Reductions -/

/-- One side of a 2-edge-cut: vertices `S`, internal edges of `S`, plus `none` connecting `u1` to `u2`. -/
noncomputable def sideTwoCut {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (S : Finset V) {u1 u2 : V} (hu1 : u1 ∈ S) (hu2 : u2 ∈ S) (hu12 : u1 ≠ u2) :
    MGraph {v : V // v ∈ S} (Option {e : E // ∀ w ∈ M.ends e, w ∈ S}) where
  ends
    | none => s(⟨u1, hu1⟩, ⟨u2, hu2⟩)
    | some e => liftSym2 e.2
  loopless
    | none => by simp [Sym2.mk_isDiag_iff, hu12]
    | some e => not_isDiag_liftSym2 e.2 (M.loopless e.1)

lemma sideTwoCut_props {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (hcub : IsCubic M) (hno1 : NoOneCut M) (S : Finset V)
    {e1 e2 : E} (hne : e1 ≠ e2) (hcut : cutEdges M S = {e1, e2})
    {u1 u2 v1 v2 : V} (hu1 : u1 ∈ S) (hu2 : u2 ∈ S) (hv1 : v1 ∉ S) (hv2 : v2 ∉ S)
    (he1 : M.ends e1 = s(u1, v1)) (he2 : M.ends e2 = s(u2, v2)) (hu12 : u1 ≠ u2) :
    IsCubic (sideTwoCut M S hu1 hu2 hu12) ∧ NoOneCut (sideTwoCut M S hu1 hu2 hu12) := by
  let M1 := sideTwoCut M S hu1 hu2 hu12
  have hmem_some : ∀ (e : {e : E // ∀ w ∈ M.ends e, w ∈ S}) (x : {v : V // v ∈ S}),
      x ∈ M1.ends (some e) ↔ x.1 ∈ M.ends e.1 := fun e x => mem_liftSym2 e.2 x
  have hnot_int : ∀ e : E, (∀ w ∈ M.ends e, w ∈ S) → e ≠ e1 ∧ e ≠ e2 := by
    intro e he
    constructor
    · rintro rfl; exact hv1 (he v1 (by rw [he1]; simp))
    · rintro rfl; exact hv2 (he v2 (by rw [he2]; simp))
  have hint_iff : ∀ e : E, (∃ w ∈ S, w ∈ M.ends e) → e ≠ e1 → e ≠ e2 → ∀ w ∈ M.ends e, w ∈ S := by
    intro e ⟨a, haS, ha⟩ h1 h2 w hw
    have hnotc : e ∉ cutEdges M S := by rw [hcut]; simp [h1, h2]
    obtain ⟨x, y, _, hxy⟩ := ends_eq_pair M e
    have hsame := endpoints_same_side M S hnotc hxy
    rw [hxy, Sym2.mem_iff] at ha hw
    rcases ha with rfl | rfl <;> rcases hw with rfl | rfl <;> tauto
  constructor
  · intro x
    unfold mdeg
    have hcard : (incEdges M1 x).card = (incEdges M x.1).card := by
      let f : Option {e : E // ∀ w ∈ M.ends e, w ∈ S} → E := fun
        | none => if x.1 = u1 then e1 else e2
        | some e => e.1
      apply Finset.card_bij (fun e _ => f e)
      · intro e he
        rw [incEdges, mem_filter] at he ⊢
        refine ⟨mem_univ _, ?_⟩
        cases e with
        | none =>
          have hx : x = ⟨u1, hu1⟩ ∨ x = ⟨u2, hu2⟩ := by simpa [M1, sideTwoCut, Sym2.mem_iff] using he.2
          rcases hx with rfl | rfl
          · simp [f, he1]
          · simp [f, hu12.symm, he2]
        | some e' =>
          exact (hmem_some e' x).mp he.2
      · intro a ha b hb hab
        rw [incEdges, mem_filter] at ha hb
        cases a with
        | none =>
          cases b with
          | none => rfl
          | some b' =>
            dsimp only [f] at hab
            split_ifs at hab
            · exact absurd hab.symm (hnot_int b'.1 b'.2).1
            · exact absurd hab.symm (hnot_int b'.1 b'.2).2
        | some a' =>
          cases b with
          | none =>
            dsimp only [f] at hab
            split_ifs at hab
            · exact absurd hab (hnot_int a'.1 a'.2).1
            · exact absurd hab (hnot_int a'.1 a'.2).2
          | some b' =>
            exact congrArg some (Subtype.ext hab)
      · intro e he
        rw [incEdges, mem_filter] at he
        by_cases h1 : e = e1
        · subst h1
          have hxu : x.1 = u1 := by
            have := he.2; rw [he1, Sym2.mem_iff] at this
            rcases this with rfl | rfl
            · rfl
            · exact absurd x.2 hv1
          refine ⟨none, ?_, by simp [f, hxu]⟩
          rw [incEdges, mem_filter]
          exact ⟨mem_univ _, by simp [M1, sideTwoCut, Sym2.mem_iff, Subtype.ext_iff, hxu]⟩
        · by_cases h2 : e = e2
          · subst h2
            have hxu : x.1 = u2 := by
              have := he.2; rw [he2, Sym2.mem_iff] at this
              rcases this with rfl | rfl
              · rfl
              · exact absurd x.2 hv2
            refine ⟨none, ?_, by simp [f, hxu, hu12.symm]⟩
            rw [incEdges, mem_filter]
            exact ⟨mem_univ _, by simp [M1, sideTwoCut, Sym2.mem_iff, Subtype.ext_iff, hxu]⟩
          · have hall := hint_iff e ⟨x.1, x.2, he.2⟩ h1 h2
            refine ⟨some ⟨e, hall⟩, ?_, rfl⟩
            rw [incEdges, mem_filter]
            exact ⟨mem_univ _, (hmem_some ⟨e, hall⟩ x).mpr he.2⟩
    rw [hcard]; exact hcub x.1
  · intro T
    -- Map T to T' ⊆ S, replacing T by Tᶜ if both u1, u2 ∈ T so at most one of u1, u2 is in T!
    suffices hhalf : ∀ A : Finset {v : V // v ∈ S}, ¬ (⟨u1, hu1⟩ ∈ A ∧ ⟨u2, hu2⟩ ∈ A) →
        (cutEdges M1 A).card ≠ 1 by
      by_cases hboth : ⟨u1, hu1⟩ ∈ T ∧ ⟨u2, hu2⟩ ∈ T
      · rw [← cutEdges_compl M1 T]
        exact hhalf Tᶜ (by simp [hboth.1, hboth.2])
      · exact hhalf T hboth
    intro A hnotboth
    let A' : Finset V := A.map ⟨Subtype.val, Subtype.val_injective⟩
    have hA'sub : ∀ x ∈ A', x ∈ S := by
      intro x hx; rw [mem_map] at hx; obtain ⟨y, _, rfl⟩ := hx; exact y.2
    have hmemA' : ∀ x : {v : V // v ∈ S}, x.1 ∈ A' ↔ x ∈ A := by
      intro x; simp [A']
    have hcard : (cutEdges M1 A).card = (cutEdges M A').card := by
      let f : Option {e : E // ∀ w ∈ M.ends e, w ∈ S} → E := fun
        | none => if ⟨u1, hu1⟩ ∈ A then e1 else e2
        | some e => e.1
      apply Finset.card_bij (fun e _ => f e)
      · intro e he
        rw [mem_cutEdges_iff] at he ⊢
        obtain ⟨x, hxA, y, hyA, hend⟩ := he
        cases e with
        | none =>
          have hpair : s(x, y) = s(⟨u1, hu1⟩, ⟨u2, hu2⟩) := hend.symm
          rw [Sym2.eq_iff] at hpair
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · dsimp only [f]; rw [if_pos hxA]
            exact ⟨u1, (hmemA' ⟨u1, hu1⟩).mpr hxA, v1, fun hv => hv1 (hA'sub v1 hv), he1⟩
          · dsimp only [f]; rw [if_neg hyA]
            exact ⟨u2, (hmemA' ⟨u2, hu2⟩).mpr hxA, v2, fun hv => hv2 (hA'sub v2 hv), he2⟩
        | some e' =>
          have hxM : x.1 ∈ M.ends e'.1 := (hmem_some e' x).mp (by rw [hend]; simp)
          have hyM : y.1 ∈ M.ends e'.1 := (hmem_some e' y).mp (by rw [hend]; simp)
          have hxy : x.1 ≠ y.1 := fun h => hyA (Subtype.ext h ▸ hxA)
          exact ⟨x.1, (hmemA' x).mpr hxA, y.1, fun h => hyA ((hmemA' y).mp h),
            sym2_eq_of_mem_mem hxy hxM hyM⟩
      · intro a _ b _ hab
        cases a with
        | none =>
          cases b with
          | none => rfl
          | some b' =>
            dsimp only [f] at hab; split_ifs at hab
            · exact absurd hab.symm (hnot_int b'.1 b'.2).1
            · exact absurd hab.symm (hnot_int b'.1 b'.2).2
        | some a' =>
          cases b with
          | none =>
            dsimp only [f] at hab; split_ifs at hab
            · exact absurd hab (hnot_int a'.1 a'.2).1
            · exact absurd hab (hnot_int a'.1 a'.2).2
          | some b' => exact congrArg some (Subtype.ext hab)
      · intro e he
        rw [mem_cutEdges_iff] at he
        obtain ⟨x, hxA', y, hyA', heM⟩ := he
        have hxS : x ∈ S := hA'sub x hxA'
        by_cases h1 : e = e1
        · subst h1
          have hxu : x = u1 := by
            have : x ∈ s(u1, v1) := by rw [← he1, heM]; simp
            rw [Sym2.mem_iff] at this
            rcases this with rfl | rfl
            · rfl
            · exact absurd hxS hv1
          have hu1A : ⟨u1, hu1⟩ ∈ A := (hmemA' ⟨u1, hu1⟩).mp (hxu ▸ hxA')
          have hu2nA : ⟨u2, hu2⟩ ∉ A := fun h => hnotboth ⟨hu1A, h⟩
          refine ⟨none, ?_, by simp [f, hu1A]⟩
          rw [mem_cutEdges_iff]
          exact ⟨⟨u1, hu1⟩, hu1A, ⟨u2, hu2⟩, hu2nA, rfl⟩
        · by_cases h2 : e = e2
          · subst h2
            have hxu : x = u2 := by
              have : x ∈ s(u2, v2) := by rw [← he2, heM]; simp
              rw [Sym2.mem_iff] at this
              rcases this with rfl | rfl
              · rfl
              · exact absurd hxS hv2
            have hu2A : ⟨u2, hu2⟩ ∈ A := (hmemA' ⟨u2, hu2⟩).mp (hxu ▸ hxA')
            have hu1nA : ⟨u1, hu1⟩ ∉ A := fun h => hnotboth ⟨h, hu2A⟩
            refine ⟨none, ?_, by simp [f, hu1nA]⟩
            rw [mem_cutEdges_iff]
            exact ⟨⟨u2, hu2⟩, hu2A, ⟨u1, hu1⟩, hu1nA, Sym2.eq_swap⟩
          · have hall := hint_iff e ⟨x, hxS, by rw [heM]; simp⟩ h1 h2
            have hyS : y ∈ S := hall y (by rw [heM]; simp)
            refine ⟨some ⟨e, hall⟩, ?_, rfl⟩
            rw [mem_cutEdges_iff]
            have hx1 : (⟨x, hxS⟩ : {v // v ∈ S}) ∈ M1.ends (some ⟨e, hall⟩) :=
              (hmem_some ⟨e, hall⟩ ⟨x, hxS⟩).mpr (by rw [heM]; simp)
            have hy1 : (⟨y, hyS⟩ : {v // v ∈ S}) ∈ M1.ends (some ⟨e, hall⟩) :=
              (hmem_some ⟨e, hall⟩ ⟨y, hyS⟩).mpr (by rw [heM]; simp)
            have hxy : (⟨x, hxS⟩ : {v // v ∈ S}) ≠ ⟨y, hyS⟩ := fun h => by
              have h' : x = y := congrArg Subtype.val h
              exact hyA' (h' ▸ hxA')
            exact ⟨⟨x, hxS⟩, (hmemA' ⟨x, hxS⟩).mp hxA', ⟨y, hyS⟩,
              fun h => hyA' ((hmemA' ⟨y, hyS⟩).mpr h), sym2_eq_of_mem_mem hxy hx1 hy1⟩
    rw [hcard]; exact hno1 A'

/-- Glue 3-edge-colorings across a 2-edge-cut. -/
lemma glue_two_cut_3EC {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (S : Finset V)
    {e1 e2 : E} (hcut : cutEdges M S = {e1, e2})
    {u1 u2 v1 v2 : V} (hu1 : u1 ∈ S) (hu2 : u2 ∈ S) (hv1 : v1 ∉ S) (hv2 : v2 ∉ S)
    (he1 : M.ends e1 = s(u1, v1)) (he2 : M.ends e2 = s(u2, v2)) (hu12 : u1 ≠ u2) (hv12 : v1 ≠ v2)
    (h1 : Has3EC (sideTwoCut M S hu1 hu2 hu12))
    (h2 : Has3EC (sideTwoCut M Sᶜ (mem_compl.mpr hv1) (mem_compl.mpr hv2) hv12)) :
    Has3EC M := by
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  let σ : Equiv.Perm (Fin 3) := Equiv.swap (c2 none) (c1 none)
  let c2' : Option {e : E // ∀ w ∈ M.ends e, w ∈ Sᶜ} → Fin 3 := fun e => σ (c2 e)
  have hc2'_none : c2' none = c1 none := by simp [c2', σ]
  have hc2' : ∀ x : {v : V // v ∈ Sᶜ},
      (incEdges (sideTwoCut M Sᶜ (mem_compl.mpr hv1) (mem_compl.mpr hv2) hv12) x).image c2' = Finset.univ := by
    intro x
    change ((incEdges _ x).image (σ ∘ c2)) = Finset.univ
    rw [← Finset.image_image, hc2 x]
    ext y; simp only [mem_image, mem_univ, true_and, iff_true]; exact ⟨σ.symm y, σ.apply_symm_apply y⟩
  let c : E → Fin 3 := fun e =>
    if h12 : e = e1 ∨ e = e2 then c1 none
    else if h : ∀ w ∈ M.ends e, w ∈ S then c1 (some ⟨e, h⟩)
    else
      have h' : ∀ w ∈ M.ends e, w ∈ Sᶜ := by
        intro w hw
        have hnotc : e ∉ cutEdges M S := by rw [hcut, mem_insert, mem_singleton]; exact h12
        rw [mem_compl]
        intro hwS
        apply h
        intro z hz
        obtain ⟨a, b, _, hab⟩ := ends_eq_pair M e
        have hsame := endpoints_same_side M S hnotc hab
        rw [hab, Sym2.mem_iff] at hw hz
        rcases hw with rfl | rfl <;> rcases hz with rfl | rfl <;> tauto
      c2' (some ⟨e, h'⟩)
  have hnot_int_S : ∀ e : E, (∀ w ∈ M.ends e, w ∈ S) → ¬ (e = e1 ∨ e = e2) := by
    rintro e he (rfl | rfl)
    · exact hv1 (he v1 (by rw [he1]; simp))
    · exact hv2 (he v2 (by rw [he2]; simp))
  have hnot_int_Sc : ∀ e : E, (∀ w ∈ M.ends e, w ∈ Sᶜ) → ¬ (e = e1 ∨ e = e2) ∧ ¬ (∀ w ∈ M.ends e, w ∈ S) := by
    intro e he
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl)
      · exact (mem_compl.mp (he u1 (by rw [he1]; simp))) hu1
      · exact (mem_compl.mp (he u2 (by rw [he2]; simp))) hu2
    · intro hS
      obtain ⟨a, _, _, hab⟩ := ends_eq_pair M e
      exact (mem_compl.mp (he a (by rw [hab]; simp))) (hS a (by rw [hab]; simp))
  refine ⟨c, fun v => ?_⟩
  by_cases hv : v ∈ S
  · rw [← hc1 ⟨v, hv⟩]
    ext col
    simp only [mem_image, incEdges, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨e, hev, rfl⟩
      by_cases he12 : e = e1 ∨ e = e2
      · rcases he12 with rfl | rfl
        · have hvu : v = u1 := by
            rw [he1, Sym2.mem_iff] at hev; rcases hev with rfl | rfl
            · rfl
            · exact absurd hv hv1
          refine ⟨none, by simp [sideTwoCut, Sym2.mem_iff, Subtype.ext_iff, hvu], by simp [c]⟩
        · have hvu : v = u2 := by
            rw [he2, Sym2.mem_iff] at hev; rcases hev with rfl | rfl
            · rfl
            · exact absurd hv hv2
          refine ⟨none, by simp [sideTwoCut, Sym2.mem_iff, Subtype.ext_iff, hvu], by simp [c]⟩
      · have hS : ∀ w ∈ M.ends e, w ∈ S := by
          intro w hw
          have hnotc : e ∉ cutEdges M S := by rw [hcut, mem_insert, mem_singleton]; exact he12
          obtain ⟨a, b, _, hab⟩ := ends_eq_pair M e
          have hsame := endpoints_same_side M S hnotc hab
          rw [hab, Sym2.mem_iff] at hev hw
          rcases hev with rfl | rfl <;> rcases hw with rfl | rfl <;> tauto
        refine ⟨some ⟨e, hS⟩, (mem_liftSym2 hS ⟨v, hv⟩).mpr hev, ?_⟩
        dsimp only [c]; rw [dif_neg he12, dif_pos hS]
    · rintro ⟨e, hev, rfl⟩
      cases e with
      | none =>
        have hvu : v = u1 ∨ v = u2 := by
          have := hev; simp only [sideTwoCut, Sym2.mem_iff, Subtype.ext_iff] at this; exact this
        rcases hvu with rfl | rfl
        · exact ⟨e1, by rw [he1]; simp, by simp [c]⟩
        · exact ⟨e2, by rw [he2]; simp, by simp [c]⟩
      | some e' =>
        refine ⟨e'.1, (mem_liftSym2 e'.2 ⟨v, hv⟩).mp hev, ?_⟩
        dsimp only [c]; rw [dif_neg (hnot_int_S e'.1 e'.2), dif_pos e'.2]
  · have hvc : v ∈ Sᶜ := mem_compl.mpr hv
    rw [← hc2' ⟨v, hvc⟩]
    ext col
    simp only [mem_image, incEdges, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨e, hev, rfl⟩
      by_cases he12 : e = e1 ∨ e = e2
      · rcases he12 with rfl | rfl
        · have hvv : v = v1 := by
            rw [he1, Sym2.mem_iff] at hev; rcases hev with rfl | rfl
            · exact absurd hu1 hv
            · rfl
          refine ⟨none, by simp [sideTwoCut, Sym2.mem_iff, Subtype.ext_iff, hvv], by simp [c, hc2'_none]⟩
        · have hvv : v = v2 := by
            rw [he2, Sym2.mem_iff] at hev; rcases hev with rfl | rfl
            · exact absurd hu2 hv
            · rfl
          refine ⟨none, by simp [sideTwoCut, Sym2.mem_iff, Subtype.ext_iff, hvv], by simp [c, hc2'_none]⟩
      · have hSc : ∀ w ∈ M.ends e, w ∈ Sᶜ := by
          intro w hw
          have hnotc : e ∉ cutEdges M S := by rw [hcut, mem_insert, mem_singleton]; exact he12
          rw [mem_compl]
          obtain ⟨a, b, _, hab⟩ := ends_eq_pair M e
          have hsame := endpoints_same_side M S hnotc hab
          rw [hab, Sym2.mem_iff] at hev hw
          rcases hev with rfl | rfl <;> rcases hw with rfl | rfl <;> tauto
        have hbad := hnot_int_Sc e hSc
        refine ⟨some ⟨e, hSc⟩, (mem_liftSym2 hSc ⟨v, hvc⟩).mpr hev, ?_⟩
        dsimp only [c]; rw [dif_neg hbad.1, dif_neg hbad.2]
    · rintro ⟨e, hev, rfl⟩
      cases e with
      | none =>
        have hvv : v = v1 ∨ v = v2 := by
          have := hev; simp only [sideTwoCut, Sym2.mem_iff, Subtype.ext_iff] at this; exact this
        rcases hvv with rfl | rfl
        · exact ⟨e1, by rw [he1]; simp, by simp [c, hc2'_none]⟩
        · exact ⟨e2, by rw [he2]; simp, by simp [c, hc2'_none]⟩
      | some e' =>
        have hbad := hnot_int_Sc e'.1 e'.2
        refine ⟨e'.1, (mem_liftSym2 e'.2 ⟨v, hvc⟩).mp hev, ?_⟩
        dsimp only [c]; rw [dif_neg hbad.1, dif_neg hbad.2]

/-- Glue Petersen colorings across a 2-edge-cut using `pAut_edge`. -/
lemma glue_two_cut_PetCol {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (S : Finset V)
    {e1 e2 : E} (hcut : cutEdges M S = {e1, e2})
    {u1 u2 v1 v2 : V} (hu1 : u1 ∈ S) (hu2 : u2 ∈ S) (hv1 : v1 ∉ S) (hv2 : v2 ∉ S)
    (he1 : M.ends e1 = s(u1, v1)) (he2 : M.ends e2 = s(u2, v2)) (hu12 : u1 ≠ u2) (hv12 : v1 ≠ v2)
    (h1 : HasPetCol (sideTwoCut M S hu1 hu2 hu12))
    (h2 : HasPetCol (sideTwoCut M Sᶜ (mem_compl.mpr hv1) (mem_compl.mpr hv2) hv12)) :
    HasPetCol M := by
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  obtain ⟨fe, fv, hfe_eq, hfe_star⟩ := pAut_edge (c2 none) (c1 none)
  let c2' : Option {e : E // ∀ w ∈ M.ends e, w ∈ Sᶜ} → Fin 15 := fun e => fe (c2 e)
  have hc2'_none : c2' none = c1 none := hfe_eq
  have hc2' : ∀ x : {v : V // v ∈ Sᶜ}, ∃ w : Fin 10,
      (incEdges (sideTwoCut M Sᶜ (mem_compl.mpr hv1) (mem_compl.mpr hv2) hv12) x).image c2' = pStar w := by
    intro x
    obtain ⟨w, hw⟩ := hc2 x
    refine ⟨fv w, ?_⟩
    change ((incEdges _ x).image (fe ∘ c2)) = pStar (fv w)
    rw [← Finset.image_image, hw, hfe_star w]
  let c : E → Fin 15 := fun e =>
    if h12 : e = e1 ∨ e = e2 then c1 none
    else if h : ∀ w ∈ M.ends e, w ∈ S then c1 (some ⟨e, h⟩)
    else
      have h' : ∀ w ∈ M.ends e, w ∈ Sᶜ := by
        intro w hw
        have hnotc : e ∉ cutEdges M S := by rw [hcut, mem_insert, mem_singleton]; exact h12
        rw [mem_compl]
        intro hwS
        apply h
        intro z hz
        obtain ⟨a, b, _, hab⟩ := ends_eq_pair M e
        have hsame := endpoints_same_side M S hnotc hab
        rw [hab, Sym2.mem_iff] at hw hz
        rcases hw with rfl | rfl <;> rcases hz with rfl | rfl <;> tauto
      c2' (some ⟨e, h'⟩)
  have hnot_int_S : ∀ e : E, (∀ w ∈ M.ends e, w ∈ S) → ¬ (e = e1 ∨ e = e2) := by
    rintro e he (rfl | rfl)
    · exact hv1 (he v1 (by rw [he1]; simp))
    · exact hv2 (he v2 (by rw [he2]; simp))
  have hnot_int_Sc : ∀ e : E, (∀ w ∈ M.ends e, w ∈ Sᶜ) → ¬ (e = e1 ∨ e = e2) ∧ ¬ (∀ w ∈ M.ends e, w ∈ S) := by
    intro e he
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl)
      · exact (mem_compl.mp (he u1 (by rw [he1]; simp))) hu1
      · exact (mem_compl.mp (he u2 (by rw [he2]; simp))) hu2
    · intro hS
      obtain ⟨a, _, _, hab⟩ := ends_eq_pair M e
      exact (mem_compl.mp (he a (by rw [hab]; simp))) (hS a (by rw [hab]; simp))
  refine ⟨c, fun v => ?_⟩
  by_cases hv : v ∈ S
  · obtain ⟨w, hw⟩ := hc1 ⟨v, hv⟩
    refine ⟨w, ?_⟩
    rw [← hw]
    ext col
    simp only [mem_image, incEdges, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨e, hev, rfl⟩
      by_cases he12 : e = e1 ∨ e = e2
      · rcases he12 with rfl | rfl
        · have hvu : v = u1 := by
            rw [he1, Sym2.mem_iff] at hev; rcases hev with rfl | rfl
            · rfl
            · exact absurd hv hv1
          refine ⟨none, by simp [sideTwoCut, Sym2.mem_iff, Subtype.ext_iff, hvu], by simp [c]⟩
        · have hvu : v = u2 := by
            rw [he2, Sym2.mem_iff] at hev; rcases hev with rfl | rfl
            · rfl
            · exact absurd hv hv2
          refine ⟨none, by simp [sideTwoCut, Sym2.mem_iff, Subtype.ext_iff, hvu], by simp [c]⟩
      · have hS : ∀ w ∈ M.ends e, w ∈ S := by
          intro w hw
          have hnotc : e ∉ cutEdges M S := by rw [hcut, mem_insert, mem_singleton]; exact he12
          obtain ⟨a, b, _, hab⟩ := ends_eq_pair M e
          have hsame := endpoints_same_side M S hnotc hab
          rw [hab, Sym2.mem_iff] at hev hw
          rcases hev with rfl | rfl <;> rcases hw with rfl | rfl <;> tauto
        refine ⟨some ⟨e, hS⟩, (mem_liftSym2 hS ⟨v, hv⟩).mpr hev, ?_⟩
        dsimp only [c]; rw [dif_neg he12, dif_pos hS]
    · rintro ⟨e, hev, rfl⟩
      cases e with
      | none =>
        have hvu : v = u1 ∨ v = u2 := by
          have := hev; simp only [sideTwoCut, Sym2.mem_iff, Subtype.ext_iff] at this; exact this
        rcases hvu with rfl | rfl
        · exact ⟨e1, by rw [he1]; simp, by simp [c]⟩
        · exact ⟨e2, by rw [he2]; simp, by simp [c]⟩
      | some e' =>
        refine ⟨e'.1, (mem_liftSym2 e'.2 ⟨v, hv⟩).mp hev, ?_⟩
        dsimp only [c]; rw [dif_neg (hnot_int_S e'.1 e'.2), dif_pos e'.2]
  · have hvc : v ∈ Sᶜ := mem_compl.mpr hv
    obtain ⟨w, hw⟩ := hc2' ⟨v, hvc⟩
    refine ⟨w, ?_⟩
    rw [← hw]
    ext col
    simp only [mem_image, incEdges, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨e, hev, rfl⟩
      by_cases he12 : e = e1 ∨ e = e2
      · rcases he12 with rfl | rfl
        · have hvv : v = v1 := by
            rw [he1, Sym2.mem_iff] at hev; rcases hev with rfl | rfl
            · exact absurd hu1 hv
            · rfl
          refine ⟨none, by simp [sideTwoCut, Sym2.mem_iff, Subtype.ext_iff, hvv], by simp [c, hc2'_none]⟩
        · have hvv : v = v2 := by
            rw [he2, Sym2.mem_iff] at hev; rcases hev with rfl | rfl
            · exact absurd hu2 hv
            · rfl
          refine ⟨none, by simp [sideTwoCut, Sym2.mem_iff, Subtype.ext_iff, hvv], by simp [c, hc2'_none]⟩
      · have hSc : ∀ w ∈ M.ends e, w ∈ Sᶜ := by
          intro w hw
          have hnotc : e ∉ cutEdges M S := by rw [hcut, mem_insert, mem_singleton]; exact he12
          rw [mem_compl]
          obtain ⟨a, b, _, hab⟩ := ends_eq_pair M e
          have hsame := endpoints_same_side M S hnotc hab
          rw [hab, Sym2.mem_iff] at hev hw
          rcases hev with rfl | rfl <;> rcases hw with rfl | rfl <;> tauto
        have hbad := hnot_int_Sc e hSc
        refine ⟨some ⟨e, hSc⟩, (mem_liftSym2 hSc ⟨v, hvc⟩).mpr hev, ?_⟩
        dsimp only [c]; rw [dif_neg hbad.1, dif_neg hbad.2]
    · rintro ⟨e, hev, rfl⟩
      cases e with
      | none =>
        have hvv : v = v1 ∨ v = v2 := by
          have := hev; simp only [sideTwoCut, Sym2.mem_iff, Subtype.ext_iff] at this; exact this
        rcases hvv with rfl | rfl
        · exact ⟨e1, by rw [he1]; simp, by simp [c, hc2'_none]⟩
        · exact ⟨e2, by rw [he2]; simp, by simp [c, hc2'_none]⟩
      | some e' =>
        have hbad := hnot_int_Sc e'.1 e'.2
        refine ⟨e'.1, (mem_liftSym2 e'.2 ⟨v, hvc⟩).mp hev, ?_⟩
        dsimp only [c]; rw [dif_neg hbad.1, dif_neg hbad.2]

end PetH2

namespace PetH2

open Finset

/- ### Part 2d: 3-Cut Contraction, Parallel-Edge & Triangle Reductions -/

/-- Contract the complement `Sᶜ` to a single vertex `none`. -/
noncomputable def contractSide {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (S : Finset V) :
    MGraph (Option {v : V // v ∈ S}) {e : E // ∃ u ∈ S, u ∈ M.ends e} where
  ends e :=
    Sym2.map (fun v : V => if hv : v ∈ S then some ⟨v, hv⟩ else none) (M.ends e.1)
  loopless e := by
    obtain ⟨u, v, huv, he⟩ := ends_eq_pair M e.1
    rw [he, Sym2.map_mk, Sym2.mk_isDiag_iff]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp [hu, hv, huv]
    · simp [hu, hv]
    · simp [hu, hv]
    · obtain ⟨w, hwS, hw⟩ := e.2
      rw [he, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact absurd hwS hu
      · exact absurd hwS hv

lemma mem_contractSide_some {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (S : Finset V) (e : {e : E // ∃ u ∈ S, u ∈ M.ends e}) (x : {v : V // v ∈ S}) :
    some x ∈ (contractSide M S).ends e ↔ x.1 ∈ M.ends e.1 := by
  dsimp only [contractSide]
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨w, hw, hEq⟩
    by_cases hwS : w ∈ S
    · rw [dif_pos hwS] at hEq
      have hwx : w = x.1 := congrArg Subtype.val (Option.some.inj hEq)
      rw [← hwx]; exact hw
    · rw [dif_neg hwS] at hEq
      cases hEq
  · intro hx
    exact ⟨x.1, hx, dif_pos x.2⟩

lemma mem_contractSide_none {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (S : Finset V) (e : {e : E // ∃ u ∈ S, u ∈ M.ends e}) :
    none ∈ (contractSide M S).ends e ↔ e.1 ∈ cutEdges M S := by
  dsimp only [contractSide]
  rw [Sym2.mem_map, mem_cutEdges_iff]
  constructor
  · rintro ⟨v, hv, hEq⟩
    by_cases hvS : v ∈ S
    · rw [dif_pos hvS] at hEq; cases hEq
    · obtain ⟨u, huS, hu⟩ := e.2
      have huv : u ≠ v := fun h => hvS (h ▸ huS)
      exact ⟨u, huS, v, hvS, sym2_eq_of_mem_mem huv hu hv⟩
  · rintro ⟨u, huS, v, hvS, he⟩
    exact ⟨v, by rw [he]; simp, dif_neg hvS⟩

lemma contractSide_props {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (hcub : IsCubic M) (hno1 : NoOneCut M) (S : Finset V)
    (hcut3 : (cutEdges M S).card = 3) :
    IsCubic (contractSide M S) ∧ NoOneCut (contractSide M S) := by
  let M1 := contractSide M S
  constructor
  · intro x
    cases x with
    | none =>
      unfold mdeg
      have hcard : (incEdges M1 none).card = (cutEdges M S).card := by
        apply Finset.card_bij (fun e _ => e.1)
        · intro e he
          rw [incEdges, mem_filter] at he
          exact (mem_contractSide_none M S e).mp he.2
        · intro e1 _ e2 _ h; exact Subtype.ext h
        · intro e he
          obtain ⟨u, huS, _, _, hend⟩ := (mem_cutEdges_iff M S e).mp he
          refine ⟨⟨e, u, huS, by rw [hend]; simp⟩, ?_, rfl⟩
          rw [incEdges, mem_filter]
          exact ⟨mem_univ _, (mem_contractSide_none M S _).mpr he⟩
      rw [hcard, hcut3]
    | some v =>
      unfold mdeg
      have hcard : (incEdges M1 (some v)).card = (incEdges M v.1).card := by
        apply Finset.card_bij (fun e _ => e.1)
        · intro e he
          rw [incEdges, mem_filter] at he ⊢
          exact ⟨mem_univ _, (mem_contractSide_some M S e v).mp he.2⟩
        · intro e1 _ e2 _ h; exact Subtype.ext h
        · intro e he
          rw [incEdges, mem_filter] at he
          refine ⟨⟨e, v.1, v.2, he.2⟩, ?_, rfl⟩
          rw [incEdges, mem_filter]
          exact ⟨mem_univ _, (mem_contractSide_some M S _ v).mpr he.2⟩
      rw [hcard]; exact hcub v.1
  · intro T
    suffices hhalf : ∀ A : Finset (Option {v : V // v ∈ S}), none ∉ A → (cutEdges M1 A).card ≠ 1 by
      by_cases hnone : none ∈ T
      · rw [← cutEdges_compl M1 T]
        exact hhalf Tᶜ (by simp [hnone])
      · exact hhalf T hnone
    intro A hnone
    let A' : Finset V := S.filter (fun v => ∃ hv : v ∈ S, some ⟨v, hv⟩ ∈ A)
    have hA'sub : ∀ v ∈ A', v ∈ S := fun v hv => (mem_filter.mp hv).1
    have hmemA' : ∀ x : {v : V // v ∈ S}, x.1 ∈ A' ↔ some x ∈ A := by
      intro x; simp [A', x.2]
    have hcard : (cutEdges M1 A).card = (cutEdges M A').card := by
      apply Finset.card_bij (fun e _ => e.1)
      · intro e he
        rw [mem_cutEdges_iff] at he ⊢
        obtain ⟨a, haA, b, hbA, hend⟩ := he
        cases a with
        | none => exact absurd haA hnone
        | some u =>
          have huM : u.1 ∈ M.ends e.1 := (mem_contractSide_some M S e u).mp (by rw [hend]; simp)
          cases b with
          | none =>
            have hc : e.1 ∈ cutEdges M S := (mem_contractSide_none M S e).mp (by rw [hend]; simp)
            obtain ⟨u', hu'S, v', hv'S, heM⟩ := (mem_cutEdges_iff M S e.1).mp hc
            have huu : u.1 = u' := by
              rw [heM, Sym2.mem_iff] at huM
              rcases huM with h1 | h1
              · exact h1
              · exact absurd (h1 ▸ u.2) hv'S
            exact ⟨u.1, (hmemA' u).mpr haA, v', fun hv => hv'S (hA'sub v' hv), huu ▸ heM⟩
          | some v =>
            have hvM : v.1 ∈ M.ends e.1 := (mem_contractSide_some M S e v).mp (by rw [hend]; simp)
            have huv : u.1 ≠ v.1 := fun h => hbA (congrArg some (Subtype.ext h) ▸ haA)
            exact ⟨u.1, (hmemA' u).mpr haA, v.1, fun hv => hbA ((hmemA' v).mp hv),
              sym2_eq_of_mem_mem huv huM hvM⟩
      · intro e1 _ e2 _ h; exact Subtype.ext h
      · intro e he
        rw [mem_cutEdges_iff] at he
        obtain ⟨u, huA', v, hvA', heM⟩ := he
        have huS : u ∈ S := hA'sub u huA'
        let e0 : {e : E // ∃ w ∈ S, w ∈ M.ends e} := ⟨e, u, huS, by rw [heM]; simp⟩
        refine ⟨e0, ?_, rfl⟩
        rw [mem_cutEdges_iff]
        have hu1 : some ⟨u, huS⟩ ∈ M1.ends e0 :=
          (mem_contractSide_some M S e0 ⟨u, huS⟩).mpr (by rw [heM]; simp)
        by_cases hvS : v ∈ S
        · have hv1 : some ⟨v, hvS⟩ ∈ M1.ends e0 :=
            (mem_contractSide_some M S e0 ⟨v, hvS⟩).mpr (by rw [heM]; simp)
          have huv : (some ⟨u, huS⟩ : Option {w // w ∈ S}) ≠ some ⟨v, hvS⟩ := fun h => by
            have h' : u = v := congrArg Subtype.val (Option.some.inj h)
            exact hvA' (h' ▸ huA')
          exact ⟨some ⟨u, huS⟩, (hmemA' ⟨u, huS⟩).mp huA', some ⟨v, hvS⟩,
            fun h => hvA' ((hmemA' ⟨v, hvS⟩).mpr h), sym2_eq_of_mem_mem huv hu1 hv1⟩
        · have hc : e ∈ cutEdges M S := (mem_cutEdges_iff M S e).mpr ⟨u, huS, v, hvS, heM⟩
          have hn1 : none ∈ M1.ends e0 := (mem_contractSide_none M S e0).mpr hc
          exact ⟨some ⟨u, huS⟩, (hmemA' ⟨u, huS⟩).mp huA', none, hnone,
            sym2_eq_of_mem_mem (Option.some_ne_none _) hu1 hn1⟩
    rw [hcard]; exact hno1 A'

/-- Helper: given a permutation of 3 distinct elements in `Fin 3`, build `Equiv.Perm (Fin 3)` mapping `(a1,b1,c1) ↦ (a2,b2,c2)`. -/
lemma perm_fin3_triple {a1 b1 c1 a2 b2 c2 : Fin 3}
    (h12 : a1 ≠ b1) (h13 : a1 ≠ c1) (h23 : b1 ≠ c1)
    (h12' : a2 ≠ b2) (h13' : a2 ≠ c2) (h23' : b2 ≠ c2) :
    ∃ σ : Equiv.Perm (Fin 3), σ a1 = a2 ∧ σ b1 = b2 ∧ σ c1 = c2 := by
  let f : Fin 3 → Fin 3 := fun x => if x = a1 then a2 else if x = b1 then b2 else c2
  let g : Fin 3 → Fin 3 := fun y => if y = a2 then a1 else if y = b2 then b1 else c1
  have h1 : ∀ x : Fin 3, x = a1 ∨ x = b1 ∨ x = c1 := by
    intro x; fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;> fin_cases x <;> simp_all
  have h2 : ∀ y : Fin 3, y = a2 ∨ y = b2 ∨ y = c2 := by
    intro y; fin_cases a2 <;> fin_cases b2 <;> fin_cases c2 <;> fin_cases y <;> simp_all
  refine ⟨⟨f, g, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x; rcases h1 x with rfl | rfl | rfl <;> simp [f, g, h12.symm, h13.symm, h23.symm, h12'.symm, h13'.symm, h23'.symm]
  · intro y; rcases h2 y with rfl | rfl | rfl <;> simp [f, g, h12.symm, h13.symm, h23.symm, h12'.symm, h13'.symm, h23'.symm]
  · simp [f]
  · simp [f, h12.symm]
  · simp [f, h13.symm, h23.symm]

/-- Glue 3-edge-colorings across a 3-edge-cut. -/
lemma glue_three_cut_3EC {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (S : Finset V) (hcut3 : (cutEdges M S).card = 3)
    (h1 : Has3EC (contractSide M S)) (h2 : Has3EC (contractSide M Sᶜ)) :
    Has3EC M := by
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  obtain ⟨e1, e2, e3, h12, h13, h23, hcut_eq⟩ := Finset.card_eq_three.mp hcut3
  have hmkS : ∀ e ∈ cutEdges M S, ∃ u ∈ S, u ∈ M.ends e := fun e he => by
    obtain ⟨u, huS, _, _, hend⟩ := (mem_cutEdges_iff M S e).mp he
    exact ⟨u, huS, by rw [hend]; simp⟩
  have hmkSc : ∀ e ∈ cutEdges M S, ∃ u ∈ Sᶜ, u ∈ M.ends e := fun e he => by
    obtain ⟨_, _, v, hvS, hend⟩ := (mem_cutEdges_iff M S e).mp he
    exact ⟨v, mem_compl.mpr hvS, by rw [hend]; simp⟩
  have he1c : e1 ∈ cutEdges M S := by rw [hcut_eq]; simp
  have he2c : e2 ∈ cutEdges M S := by rw [hcut_eq]; simp
  have he3c : e3 ∈ cutEdges M S := by rw [hcut_eq]; simp
  let e1S : {e : E // ∃ u ∈ S, u ∈ M.ends e} := ⟨e1, hmkS e1 he1c⟩
  let e2S : {e : E // ∃ u ∈ S, u ∈ M.ends e} := ⟨e2, hmkS e2 he2c⟩
  let e3S : {e : E // ∃ u ∈ S, u ∈ M.ends e} := ⟨e3, hmkS e3 he3c⟩
  let e1C : {e : E // ∃ u ∈ Sᶜ, u ∈ M.ends e} := ⟨e1, hmkSc e1 he1c⟩
  let e2C : {e : E // ∃ u ∈ Sᶜ, u ∈ M.ends e} := ⟨e2, hmkSc e2 he2c⟩
  let e3C : {e : E // ∃ u ∈ Sᶜ, u ∈ M.ends e} := ⟨e3, hmkSc e3 he3c⟩
  have hinc1 : incEdges (contractSide M S) none = {e1S, e2S, e3S} := by
    ext e
    simp only [incEdges, mem_filter, mem_univ, true_and, mem_contractSide_none, hcut_eq,
      mem_insert, mem_singleton, Subtype.ext_iff, e1S, e2S, e3S]
  have hinc2 : incEdges (contractSide M Sᶜ) none = {e1C, e2C, e3C} := by
    ext e
    simp only [incEdges, mem_filter, mem_univ, true_and, mem_contractSide_none, cutEdges_compl,
      hcut_eq, mem_insert, mem_singleton, Subtype.ext_iff, e1C, e2C, e3C]
  have hdistinct : ∀ {α : Type} [DecidableEq α] {f : α → Fin 3} {x y z : α},
      ({x, y, z} : Finset α).image f = Finset.univ → f x ≠ f y ∧ f x ≠ f z ∧ f y ≠ f z := by
    intro α _ f x y z h
    have hcard : (({x, y, z} : Finset α).image f).card = 3 := by rw [h]; decide
    rw [image_insert, image_insert, image_singleton] at hcard
    refine ⟨?_, ?_, ?_⟩
    · intro heq; rw [heq] at hcard
      have : ({f y, f y, f z} : Finset (Fin 3)) = {f y, f z} := by ext a; simp
      rw [this] at hcard; have := card_insert_le (f y) {f z}; simp at this; omega
    · intro heq; rw [heq] at hcard
      have : ({f z, f y, f z} : Finset (Fin 3)) = {f y, f z} := by ext a; simp [or_comm]
      rw [this] at hcard; have := card_insert_le (f y) {f z}; simp at this; omega
    · intro heq; rw [heq] at hcard
      have : ({f x, f z, f z} : Finset (Fin 3)) = {f x, f z} := by ext a; simp
      rw [this] at hcard; have := card_insert_le (f x) {f z}; simp at this; omega
  have hd1 := hdistinct (hinc1 ▸ hc1 none)
  have hd2 := hdistinct (hinc2 ▸ hc2 none)
  obtain ⟨σ, hs1, hs2, hs3⟩ := perm_fin3_triple hd2.1 hd2.2.1 hd2.2.2 hd1.1 hd1.2.1 hd1.2.2
  let c2' : {e : E // ∃ u ∈ Sᶜ, u ∈ M.ends e} → Fin 3 := fun e => σ (c2 e)
  have hc2' : ∀ x, (incEdges (contractSide M Sᶜ) x).image c2' = Finset.univ := by
    intro x
    change ((incEdges _ x).image (σ ∘ c2)) = Finset.univ
    rw [← Finset.image_image, hc2 x]
    ext y; simp only [mem_image, mem_univ, true_and, iff_true]; exact ⟨σ.symm y, σ.apply_symm_apply y⟩
  have hagree : ∀ (e : E) (hS : ∃ u ∈ S, u ∈ M.ends e) (hSc : ∃ u ∈ Sᶜ, u ∈ M.ends e),
      c1 ⟨e, hS⟩ = c2' ⟨e, hSc⟩ := by
    intro e hS hSc
    have hc : e ∈ cutEdges M S := mem_filter.mpr ⟨mem_univ _, hS, hSc⟩
    rw [hcut_eq, mem_insert, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact hs1.symm
    · exact hs2.symm
    · exact hs3.symm
  let c : E → Fin 3 := fun e =>
    if h : ∃ u ∈ S, u ∈ M.ends e then c1 ⟨e, h⟩
    else
      have h' : ∃ u ∈ Sᶜ, u ∈ M.ends e := by
        obtain ⟨a, _, _, hab⟩ := ends_eq_pair M e
        exact ⟨a, mem_compl.mpr (fun haS => h ⟨a, haS, by rw [hab]; simp⟩), by rw [hab]; simp⟩
      c2' ⟨e, h'⟩
  refine ⟨c, fun v => ?_⟩
  by_cases hv : v ∈ S
  · rw [← hc1 (some ⟨v, hv⟩)]
    ext col
    simp only [mem_image, incEdges, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨e, hev, rfl⟩
      have hS : ∃ u ∈ S, u ∈ M.ends e := ⟨v, hv, hev⟩
      refine ⟨⟨e, hS⟩, (mem_contractSide_some M S ⟨e, hS⟩ ⟨v, hv⟩).mpr hev, by simp [c, hS]⟩
    · rintro ⟨e, hev, rfl⟩
      exact ⟨e.1, (mem_contractSide_some M S e ⟨v, hv⟩).mp hev, by simp [c, e.2]⟩
  · have hvc : v ∈ Sᶜ := mem_compl.mpr hv
    rw [← hc2' (some ⟨v, hvc⟩)]
    ext col
    simp only [mem_image, incEdges, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨e, hev, rfl⟩
      have hSc : ∃ u ∈ Sᶜ, u ∈ M.ends e := ⟨v, hvc, hev⟩
      refine ⟨⟨e, hSc⟩, (mem_contractSide_some M Sᶜ ⟨e, hSc⟩ ⟨v, hvc⟩).mpr hev, ?_⟩
      by_cases hS : ∃ u ∈ S, u ∈ M.ends e
      · simp only [c, dif_pos hS]; exact (hagree e hS hSc).symm
      · simp only [c, dif_neg hS]
    · rintro ⟨e, hev, rfl⟩
      refine ⟨e.1, (mem_contractSide_some M Sᶜ e ⟨v, hvc⟩).mp hev, ?_⟩
      by_cases hS : ∃ u ∈ S, u ∈ M.ends e.1
      · simp only [c, dif_pos hS]; exact hagree e.1 hS e.2
      · simp only [c, dif_neg hS]

/-- Glue Petersen colorings across a 3-edge-cut using `pAut_ordered_star`. -/
lemma glue_three_cut_PetCol {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (S : Finset V) (hcut3 : (cutEdges M S).card = 3)
    (h1 : HasPetCol (contractSide M S)) (h2 : HasPetCol (contractSide M Sᶜ)) :
    HasPetCol M := by
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  obtain ⟨e1, e2, e3, _, _, _, hcut_eq⟩ := Finset.card_eq_three.mp hcut3
  have hmkS : ∀ e ∈ cutEdges M S, ∃ u ∈ S, u ∈ M.ends e := fun e he => by
    obtain ⟨u, huS, _, _, hend⟩ := (mem_cutEdges_iff M S e).mp he
    exact ⟨u, huS, by rw [hend]; simp⟩
  have hmkSc : ∀ e ∈ cutEdges M S, ∃ u ∈ Sᶜ, u ∈ M.ends e := fun e he => by
    obtain ⟨_, _, v, hvS, hend⟩ := (mem_cutEdges_iff M S e).mp he
    exact ⟨v, mem_compl.mpr hvS, by rw [hend]; simp⟩
  have he1c : e1 ∈ cutEdges M S := by rw [hcut_eq]; simp
  have he2c : e2 ∈ cutEdges M S := by rw [hcut_eq]; simp
  have he3c : e3 ∈ cutEdges M S := by rw [hcut_eq]; simp
  let e1S : {e : E // ∃ u ∈ S, u ∈ M.ends e} := ⟨e1, hmkS e1 he1c⟩
  let e2S : {e : E // ∃ u ∈ S, u ∈ M.ends e} := ⟨e2, hmkS e2 he2c⟩
  let e3S : {e : E // ∃ u ∈ S, u ∈ M.ends e} := ⟨e3, hmkS e3 he3c⟩
  let e1C : {e : E // ∃ u ∈ Sᶜ, u ∈ M.ends e} := ⟨e1, hmkSc e1 he1c⟩
  let e2C : {e : E // ∃ u ∈ Sᶜ, u ∈ M.ends e} := ⟨e2, hmkSc e2 he2c⟩
  let e3C : {e : E // ∃ u ∈ Sᶜ, u ∈ M.ends e} := ⟨e3, hmkSc e3 he3c⟩
  have hinc1 : incEdges (contractSide M S) none = {e1S, e2S, e3S} := by
    ext e
    simp only [incEdges, mem_filter, mem_univ, true_and, mem_contractSide_none, hcut_eq,
      mem_insert, mem_singleton, Subtype.ext_iff, e1S, e2S, e3S]
  have hinc2 : incEdges (contractSide M Sᶜ) none = {e1C, e2C, e3C} := by
    ext e
    simp only [incEdges, mem_filter, mem_univ, true_and, mem_contractSide_none, cutEdges_compl,
      hcut_eq, mem_insert, mem_singleton, Subtype.ext_iff, e1C, e2C, e3C]
  obtain ⟨w1, hw1⟩ := hc1 none
  obtain ⟨w2, hw2⟩ := hc2 none
  rw [hinc1, image_insert, image_insert, image_singleton] at hw1
  rw [hinc2, image_insert, image_insert, image_singleton] at hw2
  have hdistinct : ∀ {w : Fin 10} {a b c : Fin 15},
      ({a, b, c} : Finset (Fin 15)) = pStar w →
      a ∈ pStar w ∧ b ∈ pStar w ∧ c ∈ pStar w ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    intro w a b c h
    have hcard : ({a, b, c} : Finset (Fin 15)).card = 3 := by rw [h, card_pStar]
    refine ⟨h ▸ by simp, h ▸ by simp, h ▸ by simp, ?_, ?_, ?_⟩
    · intro heq; rw [heq] at hcard
      have : ({b, b, c} : Finset (Fin 15)) = {b, c} := by ext z; simp
      rw [this] at hcard; have := card_insert_le b {c}; simp at this; omega
    · intro heq; rw [heq] at hcard
      have : ({c, b, c} : Finset (Fin 15)) = {b, c} := by ext z; simp [or_comm]
      rw [this] at hcard; have := card_insert_le b {c}; simp at this; omega
    · intro heq; rw [heq] at hcard
      have : ({a, c, c} : Finset (Fin 15)) = {a, c} := by ext z; simp
      rw [this] at hcard; have := card_insert_le a {c}; simp at this; omega
  obtain ⟨ha1, hb1, hc1', hd12, hd13, hd23⟩ := hdistinct hw1
  obtain ⟨ha2, hb2, hc2', hd12', hd13', hd23'⟩ := hdistinct hw2
  obtain ⟨fe, fv, hs1, hs2, hs3, hfe_star⟩ :=
    pAut_ordered_star ha2 hb2 hc2' hd12' hd13' hd23' ha1 hb1 hc1' hd12 hd13 hd23
  let c2' : {e : E // ∃ u ∈ Sᶜ, u ∈ M.ends e} → Fin 15 := fun e => fe (c2 e)
  have hc2' : ∀ x, ∃ w : Fin 10, (incEdges (contractSide M Sᶜ) x).image c2' = pStar w := by
    intro x
    obtain ⟨w, hw⟩ := hc2 x
    refine ⟨fv w, ?_⟩
    change ((incEdges _ x).image (fe ∘ c2)) = pStar (fv w)
    rw [← Finset.image_image, hw, hfe_star w]
  have hagree : ∀ (e : E) (hS : ∃ u ∈ S, u ∈ M.ends e) (hSc : ∃ u ∈ Sᶜ, u ∈ M.ends e),
      c1 ⟨e, hS⟩ = c2' ⟨e, hSc⟩ := by
    intro e hS hSc
    have hc : e ∈ cutEdges M S := mem_filter.mpr ⟨mem_univ _, hS, hSc⟩
    rw [hcut_eq, mem_insert, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact hs1.symm
    · exact hs2.symm
    · exact hs3.symm
  let c : E → Fin 15 := fun e =>
    if h : ∃ u ∈ S, u ∈ M.ends e then c1 ⟨e, h⟩
    else
      have h' : ∃ u ∈ Sᶜ, u ∈ M.ends e := by
        obtain ⟨a, _, _, hab⟩ := ends_eq_pair M e
        exact ⟨a, mem_compl.mpr (fun haS => h ⟨a, haS, by rw [hab]; simp⟩), by rw [hab]; simp⟩
      c2' ⟨e, h'⟩
  refine ⟨c, fun v => ?_⟩
  by_cases hv : v ∈ S
  · obtain ⟨w, hw⟩ := hc1 (some ⟨v, hv⟩)
    refine ⟨w, ?_⟩
    rw [← hw]
    ext col
    simp only [mem_image, incEdges, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨e, hev, rfl⟩
      have hS : ∃ u ∈ S, u ∈ M.ends e := ⟨v, hv, hev⟩
      refine ⟨⟨e, hS⟩, (mem_contractSide_some M S ⟨e, hS⟩ ⟨v, hv⟩).mpr hev, by simp [c, hS]⟩
    · rintro ⟨e, hev, rfl⟩
      exact ⟨e.1, (mem_contractSide_some M S e ⟨v, hv⟩).mp hev, by simp [c, e.2]⟩
  · have hvc : v ∈ Sᶜ := mem_compl.mpr hv
    obtain ⟨w, hw⟩ := hc2' (some ⟨v, hvc⟩)
    refine ⟨w, ?_⟩
    rw [← hw]
    ext col
    simp only [mem_image, incEdges, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨e, hev, rfl⟩
      have hSc : ∃ u ∈ Sᶜ, u ∈ M.ends e := ⟨v, hvc, hev⟩
      refine ⟨⟨e, hSc⟩, (mem_contractSide_some M Sᶜ ⟨e, hSc⟩ ⟨v, hvc⟩).mpr hev, ?_⟩
      by_cases hS : ∃ u ∈ S, u ∈ M.ends e
      · simp only [c, dif_pos hS]; exact (hagree e hS hSc).symm
      · simp only [c, dif_neg hS]
    · rintro ⟨e, hev, rfl⟩
      refine ⟨e.1, (mem_contractSide_some M Sᶜ e ⟨v, hvc⟩).mp hev, ?_⟩
      by_cases hS : ∃ u ∈ S, u ∈ M.ends e.1
      · simp only [c, dif_pos hS]; exact hagree e.1 hS e.2
      · simp only [c, dif_neg hS]

/-- In a cubic multigraph with `NoOneCut`, `NoZeroCut`, `NoTwoCut`, and `card V > 2`, there are no parallel edges. -/
lemma simple_of_no_small_cuts {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (hcub : IsCubic M) (hno1 : NoOneCut M)
    (hno0 : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → cutEdges M S ≠ ∅)
    (hno2 : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → (cutEdges M S).card ≠ 2)
    (hgt2 : 2 < Fintype.card V) :
    ∀ e1 e2 : E, M.ends e1 = M.ends e2 → e1 = e2 := by
  intro e1 e2 heq
  by_contra hne
  obtain ⟨u, v, huv, hu1⟩ := ends_eq_pair M e1
  have hu2 : M.ends e2 = s(u, v) := heq.symm.trans hu1
  let S : Finset V := {u, v}
  have hSne : S.Nonempty := ⟨u, by simp [S]⟩
  have hScard : S.card = 2 := card_pair huv
  have hScne : Sᶜ.Nonempty := by
    rw [← card_pos, card_compl, hScard]; omega
  have hsub : cutEdges M S ⊆ ((incEdges M u).erase e1 |>.erase e2) ∪
      ((incEdges M v).erase e1 |>.erase e2) := by
    intro e he
    obtain ⟨x, hxS, y, hyS, hend⟩ := (mem_cutEdges_iff M S e).mp he
    have he1 : e ≠ e1 := by
      rintro rfl; rw [hu1] at hend
      have : y ∈ s(u, v) := by rw [hend]; simp
      rw [Sym2.mem_iff] at this
      exact hyS (by simp [S, this])
    have he2 : e ≠ e2 := by
      rintro rfl; rw [hu2] at hend
      have : y ∈ s(u, v) := by rw [hend]; simp
      rw [Sym2.mem_iff] at this
      exact hyS (by simp [S, this])
    simp only [S, mem_insert, mem_singleton] at hxS
    rw [mem_union]
    rcases hxS with rfl | rfl
    · left
      exact mem_erase.mpr ⟨he2, mem_erase.mpr ⟨he1, mem_filter.mpr ⟨mem_univ _, by rw [hend]; simp⟩⟩⟩
    · right
      exact mem_erase.mpr ⟨he2, mem_erase.mpr ⟨he1, mem_filter.mpr ⟨mem_univ _, by rw [hend]; simp⟩⟩⟩
  have hcu : ((incEdges M u).erase e1 |>.erase e2).card = 1 := by
    have h1m : e1 ∈ incEdges M u := mem_filter.mpr ⟨mem_univ _, by rw [hu1]; simp⟩
    have h2m : e2 ∈ (incEdges M u).erase e1 :=
      mem_erase.mpr ⟨Ne.symm hne, mem_filter.mpr ⟨mem_univ _, by rw [hu2]; simp⟩⟩
    rw [card_erase_of_mem h2m, card_erase_of_mem h1m]
    have h3 : (incEdges M u).card = 3 := hcub u
    omega
  have hcv : ((incEdges M v).erase e1 |>.erase e2).card = 1 := by
    have h1m : e1 ∈ incEdges M v := mem_filter.mpr ⟨mem_univ _, by rw [hu1]; simp⟩
    have h2m : e2 ∈ (incEdges M v).erase e1 :=
      mem_erase.mpr ⟨Ne.symm hne, mem_filter.mpr ⟨mem_univ _, by rw [hu2]; simp⟩⟩
    rw [card_erase_of_mem h2m, card_erase_of_mem h1m]
    have h3 : (incEdges M v).card = 3 := hcub v
    omega
  have hle : (cutEdges M S).card ≤ 2 := by
    have h1 := card_le_card hsub
    have h2 := card_union_le ((incEdges M u).erase e1 |>.erase e2) ((incEdges M v).erase e1 |>.erase e2)
    omega
  have hne0 : (cutEdges M S).card ≠ 0 := by
    intro h0; exact hno0 S hSne hScne (card_eq_zero.mp h0)
  have hne1 : (cutEdges M S).card ≠ 1 := hno1 S
  have hne2 : (cutEdges M S).card ≠ 2 := hno2 S hSne hScne
  omega

/-- In a simple cubic multigraph with `NoOneCut`, `NoZeroCut`, `NoTwoCut`, `NoNontrivialThreeCut`, and `card V ≥ 6`, there are no triangles. -/
lemma triangle_free_of_no_small_cuts {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (hcub : IsCubic M) (hno1 : NoOneCut M)
    (hno0 : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → cutEdges M S ≠ ∅)
    (hno2 : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → (cutEdges M S).card ≠ 2)
    (hno3 : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → (cutEdges M S).card ≠ 3)
    (hge6 : 6 ≤ Fintype.card V) :
    ∀ x y z : V, ∀ e1 e2 e3 : E,
      M.ends e1 = s(x, y) → M.ends e2 = s(y, z) → M.ends e3 = s(z, x) → False := by
  intro x y z e1 e2 e3 h1 h2 h3
  have hxy : x ≠ y := by intro h; subst h; exact M.loopless e1 (by rw [h1]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hyz : y ≠ z := by intro h; subst h; exact M.loopless e2 (by rw [h2]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hzx : z ≠ x := by intro h; subst h; exact M.loopless e3 (by rw [h3]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have h12 : e1 ≠ e2 := by
    intro h; subst h; rw [h1] at h2; rw [Sym2.eq_iff] at h2
    rcases h2 with ⟨h', _⟩ | ⟨h', _⟩
    · exact hxy h'
    · exact hzx h'.symm
  have h13 : e1 ≠ e3 := by
    intro h; subst h; rw [h1] at h3; rw [Sym2.eq_iff] at h3
    rcases h3 with ⟨h', _⟩ | ⟨_, h'⟩
    · exact hzx h'.symm
    · exact hyz h'
  have h23 : e2 ≠ e3 := by
    intro h; subst h; rw [h2] at h3; rw [Sym2.eq_iff] at h3
    rcases h3 with ⟨h', _⟩ | ⟨h', _⟩
    · exact hyz h'
    · exact hxy h'.symm
  let S : Finset V := {x, y, z}
  have hScard : S.card = 3 := by
    rw [card_insert_of_notMem (by simp [hxy, hzx.symm]), card_pair hyz]
  have hSccard : 2 ≤ Sᶜ.card := by rw [card_compl, hScard]; omega
  have hSne : S.Nonempty := ⟨x, by simp [S]⟩
  have hScne : Sᶜ.Nonempty := card_pos.mp (by omega)
  have hsub : cutEdges M S ⊆
      (((incEdges M x).erase e1).erase e3) ∪
      (((incEdges M y).erase e1).erase e2) ∪
      (((incEdges M z).erase e2).erase e3) := by
    intro e he
    obtain ⟨a, haS, b, hbS, hend⟩ := (mem_cutEdges_iff M S e).mp he
    have hne1 : e ≠ e1 := by
      rintro rfl; rw [h1] at hend
      have : b ∈ s(x, y) := by rw [hend]; simp
      rw [Sym2.mem_iff] at this; rcases this with rfl | rfl <;> exact hbS (by simp [S])
    have hne2 : e ≠ e2 := by
      rintro rfl; rw [h2] at hend
      have : b ∈ s(y, z) := by rw [hend]; simp
      rw [Sym2.mem_iff] at this; rcases this with rfl | rfl <;> exact hbS (by simp [S])
    have hne3 : e ≠ e3 := by
      rintro rfl; rw [h3] at hend
      have : b ∈ s(z, x) := by rw [hend]; simp
      rw [Sym2.mem_iff] at this; rcases this with rfl | rfl <;> exact hbS (by simp [S])
    simp only [S, mem_insert, mem_singleton] at haS
    rcases haS with rfl | rfl | rfl
    · exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hne3, mem_erase.mpr ⟨hne1, mem_filter.mpr ⟨mem_univ _, by rw [hend]; simp⟩⟩⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨hne1, mem_filter.mpr ⟨mem_univ _, by rw [hend]; simp⟩⟩⟩))
    · exact mem_union_right _ (mem_erase.mpr ⟨hne3, mem_erase.mpr ⟨hne2, mem_filter.mpr ⟨mem_univ _, by rw [hend]; simp⟩⟩⟩)
  have hcx : (((incEdges M x).erase e1).erase e3).card = 1 := by
    have h1m : e1 ∈ incEdges M x := mem_filter.mpr ⟨mem_univ _, by rw [h1]; simp⟩
    have h3m : e3 ∈ (incEdges M x).erase e1 := mem_erase.mpr ⟨h13.symm, mem_filter.mpr ⟨mem_univ _, by rw [h3]; simp⟩⟩
    rw [card_erase_of_mem h3m, card_erase_of_mem h1m]; have := hcub x; unfold mdeg at this; omega
  have hcy : (((incEdges M y).erase e1).erase e2).card = 1 := by
    have h1m : e1 ∈ incEdges M y := mem_filter.mpr ⟨mem_univ _, by rw [h1]; simp⟩
    have h2m : e2 ∈ (incEdges M y).erase e1 := mem_erase.mpr ⟨h12.symm, mem_filter.mpr ⟨mem_univ _, by rw [h2]; simp⟩⟩
    rw [card_erase_of_mem h2m, card_erase_of_mem h1m]; have := hcub y; unfold mdeg at this; omega
  have hcz : (((incEdges M z).erase e2).erase e3).card = 1 := by
    have h2m : e2 ∈ incEdges M z := mem_filter.mpr ⟨mem_univ _, by rw [h2]; simp⟩
    have h3m : e3 ∈ (incEdges M z).erase e2 := mem_erase.mpr ⟨h23.symm, mem_filter.mpr ⟨mem_univ _, by rw [h3]; simp⟩⟩
    rw [card_erase_of_mem h3m, card_erase_of_mem h2m]; have := hcub z; unfold mdeg at this; omega
  have hle : (cutEdges M S).card ≤ 3 := by
    have h1' := card_le_card hsub
    have h2' := card_union_le (((incEdges M x).erase e1).erase e3 ∪ ((incEdges M y).erase e1).erase e2)
      (((incEdges M z).erase e2).erase e3)
    have h3' := card_union_le (((incEdges M x).erase e1).erase e3) (((incEdges M y).erase e1).erase e2)
    omega
  have hne0 : (cutEdges M S).card ≠ 0 := fun h0 => hno0 S hSne hScne (card_eq_zero.mp h0)
  have hne1 : (cutEdges M S).card ≠ 1 := hno1 S
  have hne2 : (cutEdges M S).card ≠ 2 := hno2 S hSne hScne
  have hne3 : (cutEdges M S).card ≠ 3 := hno3 S (by omega) hSccard
  omega

end PetH2

namespace PetH2

open Finset

/- ### Part 2e: 4-Cycle Smoothing, Petersen Isomorphism, and Bad-Pair Swap -/

def IsPetersenIso {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : MGraph V E) : Prop :=
  ∃ (ψ : V ≃ Fin 10) (χ : E ≃ Fin 15),
    ∀ e : E, Sym2.map ψ (M.ends e) = s((pEdgeEnds (χ e)).1, (pEdgeEnds (χ e)).2)

lemma hasPetCol_of_isPetersenIso {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (M : MGraph V E) (h : IsPetersenIso M) : HasPetCol M := by
  obtain ⟨ψ, χ, hχ⟩ := h
  refine ⟨χ, fun v => ⟨ψ v, ?_⟩⟩
  ext x
  simp only [mem_image, incEdges, mem_filter, mem_univ, true_and, pStar_iff_ends]
  constructor
  · rintro ⟨e, hv, rfl⟩
    have h1 : ψ v ∈ Sym2.map ψ (M.ends e) := Sym2.mem_map.mpr ⟨v, hv, rfl⟩
    rw [hχ e, Sym2.mem_iff] at h1
    exact h1.imp Eq.symm Eq.symm
  · intro hx
    refine ⟨χ.symm x, ?_, χ.apply_symm_apply x⟩
    have h1 : ψ v ∈ Sym2.map ψ (M.ends (χ.symm x)) := by
      rw [hχ (χ.symm x), χ.apply_symm_apply, Sym2.mem_iff]
      exact hx.imp Eq.symm Eq.symm
    rw [Sym2.mem_map] at h1
    obtain ⟨u, hu, huv⟩ := h1
    exact ψ.injective huv ▸ hu

/-- Structure packaging a 4-cycle `a-b-c-d-a` and its 4 outside edges in a simple triangle-free cubic multigraph. -/
structure FourCycleData {V E : Type} [DecidableEq V] (M : MGraph V E) where
  a : V
  b : V
  c : V
  d : V
  hab : a ≠ b
  hac : a ≠ c
  had : a ≠ d
  hbc : b ≠ c
  hbd : b ≠ d
  hcd : c ≠ d
  eab : E
  ebc : E
  ecd : E
  eda : E
  heab : M.ends eab = s(a, b)
  hebc : M.ends ebc = s(b, c)
  hecd : M.ends ecd = s(c, d)
  heda : M.ends eda = s(d, a)
  ea : E
  eb : E
  ec : E
  ed : E
  a' : V
  b' : V
  c' : V
  d' : V
  hea : M.ends ea = s(a, a')
  heb : M.ends eb = s(b, b')
  hec : M.ends ec = s(c, c')
  hed : M.ends ed = s(d, d')
  ha'_out : a' ∉ ({a, b, c, d} : Finset V)
  hb'_out : b' ∉ ({a, b, c, d} : Finset V)
  hc'_out : c' ∉ ({a, b, c, d} : Finset V)
  hd'_out : d' ∉ ({a, b, c, d} : Finset V)
  ha'd' : a' ≠ d'
  hb'c' : b' ≠ c'
  ha'b' : a' ≠ b'
  hc'd' : c' ≠ d'

/-- Extract full `FourCycleData` from any 4-cycle in a simple, triangle-free, cubic multigraph. -/
lemma mkFourCycleData {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (hcub : IsCubic M)
    (hsimp : ∀ e1 e2 : E, M.ends e1 = M.ends e2 → e1 = e2)
    (htf : ∀ x y z : V, ∀ e1 e2 e3 : E,
      M.ends e1 = s(x, y) → M.ends e2 = s(y, z) → M.ends e3 = s(z, x) → False)
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {eab ebc ecd eda : E}
    (heab : M.ends eab = s(a, b)) (hebc : M.ends ebc = s(b, c))
    (hecd : M.ends ecd = s(c, d)) (heda : M.ends eda = s(d, a)) :
    Nonempty (FourCycleData M) := by
  have getThird : ∀ (v x y : V) (ex ey : E), x ≠ y →
      M.ends ex = s(v, x) → M.ends ey = s(v, y) →
      ∃ (e : E) (z : V), M.ends e = s(v, z) ∧ z ≠ v ∧ z ≠ x ∧ z ≠ y := by
    intro v x y ex ey hxy hex hey
    have hne : ex ≠ ey := by
      intro h; subst h; rw [hex] at hey; rw [Sym2.eq_iff] at hey
      rcases hey with ⟨_, h⟩ | ⟨_, h2⟩
      · exact hxy h
      · exact M.loopless ex (by rw [hex, h2]; exact Sym2.mk_isDiag_iff.mpr rfl)
    have h1m : ex ∈ incEdges M v := mem_filter.mpr ⟨mem_univ _, by rw [hex]; simp⟩
    have h2m : ey ∈ (incEdges M v).erase ex :=
      mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨mem_univ _, by rw [hey]; simp⟩⟩
    have hcard : (((incEdges M v).erase ex).erase ey).card = 1 := by
      rw [card_erase_of_mem h2m, card_erase_of_mem h1m]; have := hcub v; unfold mdeg at this; omega
    obtain ⟨e, heq⟩ := Finset.card_eq_one.mp hcard
    have hmem : e ∈ ((incEdges M v).erase ex).erase ey := by rw [heq]; simp
    have hne_y : e ≠ ey := (mem_erase.mp hmem).1
    have hne_x : e ≠ ex := (mem_erase.mp (mem_erase.mp hmem).2).1
    have hv : v ∈ M.ends e := (mem_filter.mp (mem_erase.mp (mem_erase.mp hmem).2).2).2
    obtain ⟨z, hzv, hez⟩ := ends_eq_of_mem M hv
    refine ⟨e, z, hez, hzv, ?_, ?_⟩
    · intro hzx; subst hzx; exact hne_x (hsimp e ex (hez.trans hex.symm))
    · intro hzy; subst hzy; exact hne_y (hsimp e ey (hez.trans hey.symm))
  obtain ⟨ea, a', hea, ha'a, ha'b, ha'd⟩ := getThird a b d eab eda hbd heab (by rw [heda, Sym2.eq_swap])
  obtain ⟨eb, b', heb, hb'b, hb'a, hb'c⟩ := getThird b a c eab ebc hac (by rw [heab, Sym2.eq_swap]) hebc
  obtain ⟨ec, c', hec, hc'c, hc'b, hc'd⟩ := getThird c b d ebc ecd hbd (by rw [hebc, Sym2.eq_swap]) hecd
  obtain ⟨ed, d', hed, hd'd, hd'c, hd'a⟩ := getThird d c a ecd eda hac.symm (by rw [hecd, Sym2.eq_swap]) heda
  have ha'c : a' ≠ c := fun h => htf a b c eab ebc ea heab hebc (by rw [hea, h, Sym2.eq_swap])
  have hb'd : b' ≠ d := fun h => htf b c d ebc ecd eb hebc hecd (by rw [heb, h, Sym2.eq_swap])
  have hc'a : c' ≠ a := fun h => htf c d a ecd eda ec hecd heda (by rw [hec, h, Sym2.eq_swap])
  have hd'b : d' ≠ b := fun h => htf d a b eda eab ed heda heab (by rw [hed, h, Sym2.eq_swap])
  have ha'd' : a' ≠ d' := fun h => htf a d a' eda ed ea (by rw [heda, Sym2.eq_swap]) (by rw [hed, h]) (by rw [hea, Sym2.eq_swap])
  have hb'c' : b' ≠ c' := fun h => htf b c b' ebc ec eb hebc (by rw [hec, h]) (by rw [heb, Sym2.eq_swap])
  have ha'b' : a' ≠ b' := fun h => htf a b a' eab eb ea heab (by rw [heb, h]) (by rw [hea, Sym2.eq_swap])
  have hc'd' : c' ≠ d' := fun h => htf c d c' ecd ed ec hecd (by rw [hed, h]) (by rw [hec, Sym2.eq_swap])
  exact ⟨⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, eab, ebc, ecd, eda, heab, hebc, hecd, heda,
    ea, eb, ec, ed, a', b', c', d', hea, heb, hec, hed,
    by simp [ha'a, ha'b, ha'c, ha'd], by simp [hb'a, hb'b, hb'c, hb'd],
    by simp [hc'a, hc'b, hc'c, hc'd], by simp [hd'a, hd'b, hd'c, hd'd],
    ha'd', hb'c', ha'b', hc'd'⟩⟩

/-- Rotate a 4-cycle `a-b-c-d-a` by 1 step to `b-c-d-a-b` so smoothing `S1` of the rotated cycle IS `S2`! -/
def FourCycleData.rotate {V E : Type} [DecidableEq V] {M : MGraph V E} (fc : FourCycleData M) :
    FourCycleData M where
  a := fc.b; b := fc.c; c := fc.d; d := fc.a
  hab := fc.hbc; hac := fc.hbd; had := fc.hab.symm; hbc := fc.hcd; hbd := fc.hac.symm; hcd := fc.had.symm
  eab := fc.ebc; ebc := fc.ecd; ecd := fc.eda; eda := fc.eab
  heab := fc.hebc; hebc := fc.hecd; hecd := fc.heda; heda := fc.heab
  ea := fc.eb; eb := fc.ec; ec := fc.ed; ed := fc.ea
  a' := fc.b'; b' := fc.c'; c' := fc.d'; d' := fc.a'
  hea := fc.heb; heb := fc.hec; hec := fc.hed; hed := fc.hea
  ha'_out := by have := fc.hb'_out; simp_all
  hb'_out := by have := fc.hc'_out; simp_all
  hc'_out := by have := fc.hd'_out; simp_all
  hd'_out := by have := fc.ha'_out; simp_all
  ha'd' := fc.ha'b'.symm; hb'c' := fc.hc'd'; ha'b' := fc.hb'c'; hc'd' := fc.ha'd'.symm

/-- The vertex set `{a, b, c, d}` of a 4-cycle. -/
def FourCycleData.verts {V E : Type} [DecidableEq V] {M : MGraph V E} (fc : FourCycleData M) : Finset V :=
  {fc.a, fc.b, fc.c, fc.d}

/-- Smoothing `S1` of a 4-cycle: delete `{a, b, c, d}` and add `inl 0 = s(a', d')`, `inl 1 = s(b', c')`. -/
noncomputable def smoothFourCycle {V E : Type} [DecidableEq V]
    (M : MGraph V E) (fc : FourCycleData M) :
    MGraph {v : V // v ∉ fc.verts} (Fin 2 ⊕ {e : E // ∀ w ∈ M.ends e, w ∉ fc.verts}) where
  ends
    | Sum.inl 0 => s(⟨fc.a', fc.ha'_out⟩, ⟨fc.d', fc.hd'_out⟩)
    | Sum.inl 1 => s(⟨fc.b', fc.hb'_out⟩, ⟨fc.c', fc.hc'_out⟩)
    | Sum.inr e => liftSym2 e.2
  loopless
    | Sum.inl 0 => by simp [Sym2.mk_isDiag_iff, Subtype.ext_iff, fc.ha'd']
    | Sum.inl 1 => by simp [Sym2.mk_isDiag_iff, Subtype.ext_iff, fc.hb'c']
    | Sum.inr e => not_isDiag_liftSym2 e.2 (M.loopless e.1)

lemma fc_incEdges_abcd {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (hcub : IsCubic M)
    (_hsimp : ∀ e1 e2 : E, M.ends e1 = M.ends e2 → e1 = e2)
    (fc : FourCycleData M) :
    incEdges M fc.a = {fc.ea, fc.eab, fc.eda} ∧
    incEdges M fc.b = {fc.eb, fc.eab, fc.ebc} ∧
    incEdges M fc.c = {fc.ec, fc.ebc, fc.ecd} ∧
    incEdges M fc.d = {fc.ed, fc.ecd, fc.eda} := by
  have mk3 : ∀ (v x y z : V) (ex ey ez : E), x ≠ y → x ≠ z → y ≠ z →
      M.ends ex = s(v, x) → M.ends ey = s(v, y) → M.ends ez = s(v, z) →
      incEdges M v = {ex, ey, ez} := by
    intro v x y z ex ey ez hxy hxz hyz hex hey hez
    have h12 : ex ≠ ey := fun h => by
      subst h; rw [hex] at hey; rw [Sym2.eq_iff] at hey
      rcases hey with ⟨_, h⟩ | ⟨_, h2⟩
      · exact hxy h
      · exact M.loopless ex (by rw [hex, h2]; exact Sym2.mk_isDiag_iff.mpr rfl)
    have h13 : ex ≠ ez := fun h => by
      subst h; rw [hex] at hez; rw [Sym2.eq_iff] at hez
      rcases hez with ⟨_, h⟩ | ⟨_, h2⟩
      · exact hxz h
      · exact M.loopless ex (by rw [hex, h2]; exact Sym2.mk_isDiag_iff.mpr rfl)
    have h23 : ey ≠ ez := fun h => by
      subst h; rw [hey] at hez; rw [Sym2.eq_iff] at hez
      rcases hez with ⟨_, h⟩ | ⟨_, h2⟩
      · exact hyz h
      · exact M.loopless ey (by rw [hey, h2]; exact Sym2.mk_isDiag_iff.mpr rfl)
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by rw [‹M.ends _ = _›]; simp⟩
    · rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]; have := hcub v; unfold mdeg at this; omega
  have ha'b : fc.a' ≠ fc.b := fun h => fc.ha'_out (by simp [h])
  have ha'd : fc.a' ≠ fc.d := fun h => fc.ha'_out (by simp [h])
  have hb'a : fc.b' ≠ fc.a := fun h => fc.hb'_out (by simp [h])
  have hb'c : fc.b' ≠ fc.c := fun h => fc.hb'_out (by simp [h])
  have hc'b : fc.c' ≠ fc.b := fun h => fc.hc'_out (by simp [h])
  have hc'd : fc.c' ≠ fc.d := fun h => fc.hc'_out (by simp [h])
  have hd'c : fc.d' ≠ fc.c := fun h => fc.hd'_out (by simp [h])
  have hd'a : fc.d' ≠ fc.a := fun h => fc.hd'_out (by simp [h])
  exact ⟨mk3 fc.a fc.a' fc.b fc.d fc.ea fc.eab fc.eda ha'b ha'd fc.hbd fc.hea fc.heab (by rw [fc.heda, Sym2.eq_swap]),
    mk3 fc.b fc.b' fc.a fc.c fc.eb fc.eab fc.ebc hb'a hb'c fc.hac fc.heb (by rw [fc.heab, Sym2.eq_swap]) fc.hebc,
    mk3 fc.c fc.c' fc.b fc.d fc.ec fc.ebc fc.ecd hc'b hc'd fc.hbd fc.hec (by rw [fc.hebc, Sym2.eq_swap]) fc.hecd,
    mk3 fc.d fc.d' fc.c fc.a fc.ed fc.ecd fc.eda hd'c hd'a fc.hac.symm fc.hed (by rw [fc.hecd, Sym2.eq_swap]) fc.heda⟩

lemma fc_edges_distinct {V E : Type} [DecidableEq V]
    (M : MGraph V E) (fc : FourCycleData M) :
    fc.ea ≠ fc.eb ∧ fc.ea ≠ fc.ec ∧ fc.ea ≠ fc.ed ∧ fc.eb ≠ fc.ec ∧ fc.eb ≠ fc.ed ∧ fc.ec ≠ fc.ed ∧
    fc.ea ≠ fc.eab ∧ fc.ea ≠ fc.ebc ∧ fc.ea ≠ fc.ecd ∧ fc.ea ≠ fc.eda ∧
    fc.eb ≠ fc.eab ∧ fc.eb ≠ fc.ebc ∧ fc.eb ≠ fc.ecd ∧ fc.eb ≠ fc.eda ∧
    fc.ec ≠ fc.eab ∧ fc.ec ≠ fc.ebc ∧ fc.ec ≠ fc.ecd ∧ fc.ec ≠ fc.eda ∧
    fc.ed ≠ fc.eab ∧ fc.ed ≠ fc.ebc ∧ fc.ed ≠ fc.ecd ∧ fc.ed ≠ fc.eda ∧
    fc.eab ≠ fc.ebc ∧ fc.eab ≠ fc.ecd ∧ fc.eab ≠ fc.eda ∧
    fc.ebc ≠ fc.ecd ∧ fc.ebc ≠ fc.eda ∧ fc.ecd ≠ fc.eda := by
  have ne_of_ends : ∀ {e1 e2 : E} {x1 y1 x2 y2 : V},
      M.ends e1 = s(x1, y1) → M.ends e2 = s(x2, y2) →
      (x1 ≠ x2 ∨ y1 ≠ y2) → (x1 ≠ y2 ∨ y1 ≠ x2) → e1 ≠ e2 := by
    intro e1 e2 x1 y1 x2 y2 h1 h2 hA hB heq
    subst heq; rw [h1, Sym2.eq_iff] at h2
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hA with h | h <;> exact h rfl
    · rcases hB with h | h <;> exact h rfl
  have ha'_ne : fc.a' ≠ fc.a ∧ fc.a' ≠ fc.b ∧ fc.a' ≠ fc.c ∧ fc.a' ≠ fc.d := by
    have := fc.ha'_out; simp only [mem_insert, mem_singleton, not_or] at this; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
  have hb'_ne : fc.b' ≠ fc.a ∧ fc.b' ≠ fc.b ∧ fc.b' ≠ fc.c ∧ fc.b' ≠ fc.d := by
    have := fc.hb'_out; simp only [mem_insert, mem_singleton, not_or] at this; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
  have hc'_ne : fc.c' ≠ fc.a ∧ fc.c' ≠ fc.b ∧ fc.c' ≠ fc.c ∧ fc.c' ≠ fc.d := by
    have := fc.hc'_out; simp only [mem_insert, mem_singleton, not_or] at this; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
  have hd'_ne : fc.d' ≠ fc.a ∧ fc.d' ≠ fc.b ∧ fc.d' ≠ fc.c ∧ fc.d' ≠ fc.d := by
    have := fc.hd'_out; simp only [mem_insert, mem_singleton, not_or] at this; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
  refine ⟨ne_of_ends fc.hea fc.heb (Or.inl fc.hab) (Or.inl hb'_ne.1.symm),
    ne_of_ends fc.hea fc.hec (Or.inl fc.hac) (Or.inl hc'_ne.1.symm),
    ne_of_ends fc.hea fc.hed (Or.inl fc.had) (Or.inl hd'_ne.1.symm),
    ne_of_ends fc.heb fc.hec (Or.inl fc.hbc) (Or.inl hc'_ne.2.1.symm),
    ne_of_ends fc.heb fc.hed (Or.inl fc.hbd) (Or.inl hd'_ne.2.1.symm),
    ne_of_ends fc.hec fc.hed (Or.inl fc.hcd) (Or.inl hd'_ne.2.2.1.symm),
    ne_of_ends fc.hea fc.heab (Or.inr ha'_ne.2.1) (Or.inl fc.hab),
    ne_of_ends fc.hea fc.hebc (Or.inl fc.hab) (Or.inl fc.hac),
    ne_of_ends fc.hea fc.hecd (Or.inl fc.hac) (Or.inl fc.had),
    ne_of_ends fc.hea fc.heda (Or.inl fc.had) (Or.inr ha'_ne.2.2.2),
    ne_of_ends fc.heb fc.heab (Or.inl fc.hab.symm) (Or.inr hb'_ne.1),
    ne_of_ends fc.heb fc.hebc (Or.inr hb'_ne.2.2.1) (Or.inl fc.hbc),
    ne_of_ends fc.heb fc.hecd (Or.inl fc.hbc) (Or.inl fc.hbd),
    ne_of_ends fc.heb fc.heda (Or.inl fc.hbd) (Or.inl fc.hab.symm),
    ne_of_ends fc.hec fc.heab (Or.inl fc.hac.symm) (Or.inl fc.hbc.symm),
    ne_of_ends fc.hec fc.hebc (Or.inl fc.hbc.symm) (Or.inr hc'_ne.2.1),
    ne_of_ends fc.hec fc.hecd (Or.inr hc'_ne.2.2.2) (Or.inl fc.hcd),
    ne_of_ends fc.hec fc.heda (Or.inl fc.hcd) (Or.inl fc.hac.symm),
    ne_of_ends fc.hed fc.heab (Or.inl fc.had.symm) (Or.inl fc.hbd.symm),
    ne_of_ends fc.hed fc.hebc (Or.inl fc.hbd.symm) (Or.inl fc.hcd.symm),
    ne_of_ends fc.hed fc.hecd (Or.inl fc.hcd.symm) (Or.inr hd'_ne.2.2.1),
    ne_of_ends fc.hed fc.heda (Or.inr hd'_ne.1) (Or.inl fc.had.symm),
    ne_of_ends fc.heab fc.hebc (Or.inl fc.hab) (Or.inl fc.hac),
    ne_of_ends fc.heab fc.hecd (Or.inl fc.hac) (Or.inl fc.had),
    ne_of_ends fc.heab fc.heda (Or.inl fc.had) (Or.inr fc.hbd),
    ne_of_ends fc.hebc fc.hecd (Or.inl fc.hbc) (Or.inl fc.hbd),
    ne_of_ends fc.hebc fc.heda (Or.inl fc.hbd) (Or.inl fc.hab.symm),
    ne_of_ends fc.hecd fc.heda (Or.inl fc.hcd) (Or.inl fc.hac.symm)⟩

/-- `smoothFourCycle M fc` is cubic and bridgeless (`NoOneCut`) when `M` is cyclically 4-edge-connected. -/
lemma smoothFourCycle_isCubic {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (hcub : IsCubic M)
    (hsimp : ∀ e1 e2 : E, M.ends e1 = M.ends e2 → e1 = e2)
    (fc : FourCycleData M) :
    IsCubic (smoothFourCycle M fc) := by
  let S1 := smoothFourCycle M fc
  have hinc := fc_incEdges_abcd M hcub hsimp fc
  have hdist := fc_edges_distinct M fc
  have hnot_out : ∀ e : E, (∀ w ∈ M.ends e, w ∉ fc.verts) →
      e ≠ fc.ea ∧ e ≠ fc.eb ∧ e ≠ fc.ec ∧ e ≠ fc.ed ∧
      e ≠ fc.eab ∧ e ≠ fc.ebc ∧ e ≠ fc.ecd ∧ e ≠ fc.eda := by
    intro e he
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; exact he fc.a (by rw [fc.hea]; simp) (by simp [FourCycleData.verts])
    · rintro rfl; exact he fc.b (by rw [fc.heb]; simp) (by simp [FourCycleData.verts])
    · rintro rfl; exact he fc.c (by rw [fc.hec]; simp) (by simp [FourCycleData.verts])
    · rintro rfl; exact he fc.d (by rw [fc.hed]; simp) (by simp [FourCycleData.verts])
    · rintro rfl; exact he fc.a (by rw [fc.heab]; simp) (by simp [FourCycleData.verts])
    · rintro rfl; exact he fc.b (by rw [fc.hebc]; simp) (by simp [FourCycleData.verts])
    · rintro rfl; exact he fc.c (by rw [fc.hecd]; simp) (by simp [FourCycleData.verts])
    · rintro rfl; exact he fc.d (by rw [fc.heda]; simp) (by simp [FourCycleData.verts])
  have hout_of_mem : ∀ (e : E) (v : V), v ∉ fc.verts → v ∈ M.ends e →
      e ≠ fc.ea → e ≠ fc.eb → e ≠ fc.ec → e ≠ fc.ed → ∀ w ∈ M.ends e, w ∉ fc.verts := by
    intro e v hv hev hnea hneb hnec hned w hw hwv
    have hwb : w = fc.a ∨ w = fc.b ∨ w = fc.c ∨ w = fc.d := by simpa [FourCycleData.verts] using hwv
    rcases hwb with rfl | rfl | rfl | rfl
    · have : e ∈ incEdges M fc.a := mem_filter.mpr ⟨mem_univ _, hw⟩
      rw [hinc.1, mem_insert, mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact hnea rfl
      · rw [fc.heab, Sym2.mem_iff] at hev; exact hv (by rcases hev with rfl | rfl <;> simp [FourCycleData.verts])
      · rw [fc.heda, Sym2.mem_iff] at hev; exact hv (by rcases hev with rfl | rfl <;> simp [FourCycleData.verts])
    · have : e ∈ incEdges M fc.b := mem_filter.mpr ⟨mem_univ _, hw⟩
      rw [hinc.2.1, mem_insert, mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact hneb rfl
      · rw [fc.heab, Sym2.mem_iff] at hev; exact hv (by rcases hev with rfl | rfl <;> simp [FourCycleData.verts])
      · rw [fc.hebc, Sym2.mem_iff] at hev; exact hv (by rcases hev with rfl | rfl <;> simp [FourCycleData.verts])
    · have : e ∈ incEdges M fc.c := mem_filter.mpr ⟨mem_univ _, hw⟩
      rw [hinc.2.2.1, mem_insert, mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact hnec rfl
      · rw [fc.hebc, Sym2.mem_iff] at hev; exact hv (by rcases hev with rfl | rfl <;> simp [FourCycleData.verts])
      · rw [fc.hecd, Sym2.mem_iff] at hev; exact hv (by rcases hev with rfl | rfl <;> simp [FourCycleData.verts])
    · have : e ∈ incEdges M fc.d := mem_filter.mpr ⟨mem_univ _, hw⟩
      rw [hinc.2.2.2, mem_insert, mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact hned rfl
      · rw [fc.hecd, Sym2.mem_iff] at hev; exact hv (by rcases hev with rfl | rfl <;> simp [FourCycleData.verts])
      · rw [fc.heda, Sym2.mem_iff] at hev; exact hv (by rcases hev with rfl | rfl <;> simp [FourCycleData.verts])
  intro x
  unfold mdeg
  let f : Fin 2 ⊕ {e : E // ∀ w ∈ M.ends e, w ∉ fc.verts} → E := fun
    | Sum.inl 0 => if x.1 = fc.a' then fc.ea else fc.ed
    | Sum.inl 1 => if x.1 = fc.b' then fc.eb else fc.ec
    | Sum.inr e => e.1
  have hcard : (incEdges S1 x).card = (incEdges M x.1).card := by
    apply Finset.card_bij (fun e _ => f e)
    · intro e he
      rw [incEdges, mem_filter] at he ⊢
      refine ⟨mem_univ _, ?_⟩
      cases e with
      | inl i =>
        fin_cases i
        · have hx : x.1 = fc.a' ∨ x.1 = fc.d' := by
            have := he.2; simp only [S1, smoothFourCycle, Sym2.mem_iff, Subtype.ext_iff] at this; exact this
          rcases hx with h | h
          · simp [f, h, fc.hea]
          · simp [f, h, fc.ha'd'.symm, fc.hed]
        · have hx : x.1 = fc.b' ∨ x.1 = fc.c' := by
            have := he.2; simp only [S1, smoothFourCycle, Sym2.mem_iff, Subtype.ext_iff] at this; exact this
          rcases hx with h | h
          · simp [f, h, fc.heb]
          · simp [f, h, fc.hb'c'.symm, fc.hec]
      | inr e' => exact (mem_liftSym2 e'.2 x).mp he.2
    · intro a ha b hb hab
      cases a with
      | inl i =>
        cases b with
        | inl j =>
          fin_cases i <;> fin_cases j
          · rfl
          · dsimp only [f] at hab; split_ifs at hab
            · exact absurd hab hdist.1
            · exact absurd hab hdist.2.1
            · exact absurd hab hdist.2.2.2.2.1.symm
            · exact absurd hab hdist.2.2.2.2.2.1.symm
          · dsimp only [f] at hab; split_ifs at hab
            · exact absurd hab.symm hdist.1
            · exact absurd hab.symm hdist.2.2.2.2.1.symm
            · exact absurd hab.symm hdist.2.1
            · exact absurd hab.symm hdist.2.2.2.2.2.1.symm
          · rfl
        | inr b' =>
          have hnb := hnot_out b'.1 b'.2
          fin_cases i <;> (dsimp only [f] at hab; split_ifs at hab <;> first
            | exact absurd hab.symm hnb.1 | exact absurd hab.symm hnb.2.1
            | exact absurd hab.symm hnb.2.2.1 | exact absurd hab.symm hnb.2.2.2.1)
      | inr a' =>
        cases b with
        | inl j =>
          have hna := hnot_out a'.1 a'.2
          fin_cases j <;> (dsimp only [f] at hab; split_ifs at hab <;> first
            | exact absurd hab hna.1 | exact absurd hab hna.2.1
            | exact absurd hab hna.2.2.1 | exact absurd hab hna.2.2.2.1)
        | inr b' => exact congrArg Sum.inr (Subtype.ext hab)
    · intro e he
      rw [incEdges, mem_filter] at he
      by_cases hea : e = fc.ea
      · subst hea
        have hx : x.1 = fc.a' := by
          have := he.2; rw [fc.hea, Sym2.mem_iff] at this
          rcases this with h | h
          · exact absurd (by rw [h]; simp [FourCycleData.verts]) x.2
          · exact h
        refine ⟨Sum.inl 0, ?_, by simp [f, hx]⟩
        rw [incEdges, mem_filter]
        exact ⟨mem_univ _, by simp [S1, smoothFourCycle, Sym2.mem_iff, Subtype.ext_iff, hx]⟩
      · by_cases hed : e = fc.ed
        · subst hed
          have hx : x.1 = fc.d' := by
            have := he.2; rw [fc.hed, Sym2.mem_iff] at this
            rcases this with h | h
            · exact absurd (by rw [h]; simp [FourCycleData.verts]) x.2
            · exact h
          refine ⟨Sum.inl 0, ?_, by simp [f, hx, fc.ha'd'.symm]⟩
          rw [incEdges, mem_filter]
          exact ⟨mem_univ _, by simp [S1, smoothFourCycle, Sym2.mem_iff, Subtype.ext_iff, hx]⟩
        · by_cases heb : e = fc.eb
          · subst heb
            have hx : x.1 = fc.b' := by
              have := he.2; rw [fc.heb, Sym2.mem_iff] at this
              rcases this with h | h
              · exact absurd (by rw [h]; simp [FourCycleData.verts]) x.2
              · exact h
            refine ⟨Sum.inl 1, ?_, by simp [f, hx]⟩
            rw [incEdges, mem_filter]
            exact ⟨mem_univ _, by simp [S1, smoothFourCycle, Sym2.mem_iff, Subtype.ext_iff, hx]⟩
          · by_cases hec : e = fc.ec
            · subst hec
              have hx : x.1 = fc.c' := by
                have := he.2; rw [fc.hec, Sym2.mem_iff] at this
                rcases this with h | h
                · exact absurd (by rw [h]; simp [FourCycleData.verts]) x.2
                · exact h
              refine ⟨Sum.inl 1, ?_, by simp [f, hx, fc.hb'c'.symm]⟩
              rw [incEdges, mem_filter]
              exact ⟨mem_univ _, by simp [S1, smoothFourCycle, Sym2.mem_iff, Subtype.ext_iff, hx]⟩
            · have hall := hout_of_mem e x.1 x.2 he.2 hea heb hec hed
              refine ⟨Sum.inr ⟨e, hall⟩, ?_, rfl⟩
              rw [incEdges, mem_filter]
              exact ⟨mem_univ _, (mem_liftSym2 hall x).mpr he.2⟩
  rw [hcard]; exact hcub x.1

end PetH2

namespace PetH2

open Finset

/-- Helper: every edge outside `{ea, eb, ec, ed, eab, ebc, ecd, eda}` has both endpoints outside `fc.verts`. -/
lemma fc_outside_of_not8 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (hcub : IsCubic M)
    (hsimp : ∀ e1 e2 : E, M.ends e1 = M.ends e2 → e1 = e2)
    (fc : FourCycleData M) (e : E)
    (hnot8 : e ∉ ({fc.ea, fc.eb, fc.ec, fc.ed, fc.eab, fc.ebc, fc.ecd, fc.eda} : Finset E)) :
    ∀ w ∈ M.ends e, w ∉ fc.verts := by
  have hinc := fc_incEdges_abcd M hcub hsimp fc
  simp only [mem_insert, mem_singleton, not_or] at hnot8
  obtain ⟨hna, hnb, hnc, hnd, hnab, hnbc, hncd, hnda⟩ := hnot8
  intro w hw hwv
  simp only [FourCycleData.verts, mem_insert, mem_singleton] at hwv
  rcases hwv with rfl | rfl | rfl | rfl
  · have hm : e ∈ incEdges M fc.a := mem_filter.mpr ⟨mem_univ _, hw⟩
    rw [hinc.1, mem_insert, mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> first | exact hna rfl | exact hnab rfl | exact hnda rfl
  · have hm : e ∈ incEdges M fc.b := mem_filter.mpr ⟨mem_univ _, hw⟩
    rw [hinc.2.1, mem_insert, mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> first | exact hnb rfl | exact hnab rfl | exact hnbc rfl
  · have hm : e ∈ incEdges M fc.c := mem_filter.mpr ⟨mem_univ _, hw⟩
    rw [hinc.2.2.1, mem_insert, mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> first | exact hnc rfl | exact hnbc rfl | exact hncd rfl
  · have hm : e ∈ incEdges M fc.d := mem_filter.mpr ⟨mem_univ _, hw⟩
    rw [hinc.2.2.2, mem_insert, mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> first | exact hnd rfl | exact hncd rfl | exact hnda rfl

/-- Helper: exact cut-membership criterion for each of the 8 cycle/attachment edges relative to `T' ∪ X`. -/
lemma fc_cut_exact {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (fc : FourCycleData M) (T : Finset {v : V // v ∉ fc.verts})
    (X : Finset V) (hX : X ⊆ fc.verts) :
    let T' : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
    let pa : {v : V // v ∉ fc.verts} := ⟨fc.a', fc.ha'_out⟩
    let pb : {v : V // v ∉ fc.verts} := ⟨fc.b', fc.hb'_out⟩
    let pc : {v : V // v ∉ fc.verts} := ⟨fc.c', fc.hc'_out⟩
    let pd : {v : V // v ∉ fc.verts} := ⟨fc.d', fc.hd'_out⟩
    (fc.ea ∈ cutEdges M (T' ∪ X) ↔ (pa ∈ T ↔ fc.a ∉ X)) ∧
    (fc.eb ∈ cutEdges M (T' ∪ X) ↔ (pb ∈ T ↔ fc.b ∉ X)) ∧
    (fc.ec ∈ cutEdges M (T' ∪ X) ↔ (pc ∈ T ↔ fc.c ∉ X)) ∧
    (fc.ed ∈ cutEdges M (T' ∪ X) ↔ (pd ∈ T ↔ fc.d ∉ X)) ∧
    (fc.eab ∈ cutEdges M (T' ∪ X) ↔ (fc.a ∈ X ↔ fc.b ∉ X)) ∧
    (fc.ebc ∈ cutEdges M (T' ∪ X) ↔ (fc.b ∈ X ↔ fc.c ∉ X)) ∧
    (fc.ecd ∈ cutEdges M (T' ∪ X) ↔ (fc.c ∈ X ↔ fc.d ∉ X)) ∧
    (fc.eda ∈ cutEdges M (T' ∪ X) ↔ (fc.d ∈ X ↔ fc.a ∉ X)) := by
  dsimp only
  set T' : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hT'out : ∀ v ∈ T', v ∉ fc.verts := by
    intro v hv; rw [mem_map] at hv; obtain ⟨x, _, rfl⟩ := hv; exact x.2
  have hmemT' : ∀ x : {v : V // v ∉ fc.verts}, x.1 ∈ T' ↔ x ∈ T := fun x => by simp [T']
  have mkE : ∀ {e : E} {u v : V}, M.ends e = s(u, v) →
      (e ∈ cutEdges M (T' ∪ X) ↔ (u ∈ T' ∪ X ↔ v ∉ T' ∪ X)) := by
    intro e u v he
    rw [mem_cutEdges_iff]
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      rw [he, Sym2.eq_iff] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    · intro hiff
      by_cases hu : u ∈ T' ∪ X
      · exact ⟨u, hu, v, hiff.mp hu, he⟩
      · have hv : v ∈ T' ∪ X := by by_contra h; exact hu (hiff.mpr h)
        exact ⟨v, hv, u, hu, by rw [he, Sym2.eq_swap]⟩
  have haT : fc.a ∉ T' := fun h => hT'out fc.a h (by simp [FourCycleData.verts])
  have hbT : fc.b ∉ T' := fun h => hT'out fc.b h (by simp [FourCycleData.verts])
  have hcT : fc.c ∉ T' := fun h => hT'out fc.c h (by simp [FourCycleData.verts])
  have hdT : fc.d ∉ T' := fun h => hT'out fc.d h (by simp [FourCycleData.verts])
  have ha'X : fc.a' ∉ X := fun h => fc.ha'_out (hX h)
  have hb'X : fc.b' ∉ X := fun h => fc.hb'_out (hX h)
  have hc'X : fc.c' ∉ X := fun h => fc.hc'_out (hX h)
  have hd'X : fc.d' ∉ X := fun h => fc.hd'_out (hX h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mkE fc.hea]; simp only [mem_union, haT, ha'X, hmemT' ⟨fc.a', fc.ha'_out⟩, false_or, or_false]; tauto
  · rw [mkE fc.heb]; simp only [mem_union, hbT, hb'X, hmemT' ⟨fc.b', fc.hb'_out⟩, false_or, or_false]; tauto
  · rw [mkE fc.hec]; simp only [mem_union, hcT, hc'X, hmemT' ⟨fc.c', fc.hc'_out⟩, false_or, or_false]; tauto
  · rw [mkE fc.hed]; simp only [mem_union, hdT, hd'X, hmemT' ⟨fc.d', fc.hd'_out⟩, false_or, or_false]; tauto
  · rw [mkE fc.heab]; simp only [mem_union, haT, hbT, false_or]
  · rw [mkE fc.hebc]; simp only [mem_union, hbT, hcT, false_or]
  · rw [mkE fc.hecd]; simp only [mem_union, hcT, hdT, false_or]
  · rw [mkE fc.heda]; simp only [mem_union, hdT, haT, false_or]

/-- `smoothFourCycle M fc` is bridgeless (`NoOneCut`) when `M` is cyclically 4-edge-connected. -/
lemma smoothFourCycle_noOneCut {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (hcub : IsCubic M) (hno1 : NoOneCut M)
    (hsimp : ∀ e1 e2 : E, M.ends e1 = M.ends e2 → e1 = e2)
    (hno2 : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → (cutEdges M S).card ≠ 2)
    (hno3 : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → (cutEdges M S).card ≠ 3)
    (fc : FourCycleData M) :
    NoOneCut (smoothFourCycle M fc) := by
  let S1 := smoothFourCycle M fc
  intro T hcard1
  obtain ⟨e0, he0_eq⟩ := Finset.card_eq_one.mp hcard1
  let T' : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hT'out : ∀ v ∈ T', v ∉ fc.verts := by
    intro v hv; rw [mem_map] at hv; obtain ⟨x, _, rfl⟩ := hv; exact x.2
  have hmemT' : ∀ x : {v : V // v ∉ fc.verts}, x.1 ∈ T' ↔ x ∈ T := fun x => by simp [T']
  let pa : {v : V // v ∉ fc.verts} := ⟨fc.a', fc.ha'_out⟩
  let pb : {v : V // v ∉ fc.verts} := ⟨fc.b', fc.hb'_out⟩
  let pc : {v : V // v ∉ fc.verts} := ⟨fc.c', fc.hc'_out⟩
  let pd : {v : V // v ∉ fc.verts} := ⟨fc.d', fc.hd'_out⟩
  have h0cross : Sum.inl 0 ∈ cutEdges S1 T ↔ (pa ∈ T ↔ pd ∉ T) := by
    rw [mem_cutEdges_iff]
    constructor
    · rintro ⟨u, huT, v, hvT, hend⟩
      have hp : s(u, v) = s(pa, pd) := hend.symm
      rw [Sym2.eq_iff] at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    · intro hiff
      by_cases ha : pa ∈ T
      · exact ⟨pa, ha, pd, hiff.mp ha, rfl⟩
      · have hd : pd ∈ T := by by_contra h; exact ha (hiff.mpr h)
        exact ⟨pd, hd, pa, ha, Sym2.eq_swap⟩
  have h1cross : Sum.inl 1 ∈ cutEdges S1 T ↔ (pb ∈ T ↔ pc ∉ T) := by
    rw [mem_cutEdges_iff]
    constructor
    · rintro ⟨u, huT, v, hvT, hend⟩
      have hp : s(u, v) = s(pb, pc) := hend.symm
      rw [Sym2.eq_iff] at hp; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    · intro hiff
      by_cases hb : pb ∈ T
      · exact ⟨pb, hb, pc, hiff.mp hb, rfl⟩
      · have hc : pc ∈ T := by by_contra h; exact hb (hiff.mpr h)
        exact ⟨pc, hc, pb, hb, Sym2.eq_swap⟩
  have hout_cross : ∀ (e : E) (he : ∀ w ∈ M.ends e, w ∉ fc.verts),
      e ∈ cutEdges M T' ↔ Sum.inr ⟨e, he⟩ ∈ cutEdges S1 T := by
    intro e he
    rw [mem_cutEdges_iff, mem_cutEdges_iff]
    constructor
    · rintro ⟨u, huT', v, hvT', hend⟩
      have huo : u ∉ fc.verts := he u (by rw [hend]; simp)
      have hvo : v ∉ fc.verts := he v (by rw [hend]; simp)
      have huv : (⟨u, huo⟩ : {w // w ∉ fc.verts}) ≠ ⟨v, hvo⟩ := fun h => by
        have h' : u = v := congrArg Subtype.val h; exact hvT' (h' ▸ huT')
      exact ⟨⟨u, huo⟩, (hmemT' ⟨u, huo⟩).mp huT', ⟨v, hvo⟩, fun h => hvT' ((hmemT' ⟨v, hvo⟩).mpr h),
        sym2_eq_of_mem_mem huv ((mem_liftSym2 he _).mpr (by rw [hend]; simp))
          ((mem_liftSym2 he _).mpr (by rw [hend]; simp))⟩
    · rintro ⟨u, huT, v, hvT, hend⟩
      have huv : u.1 ≠ v.1 := fun h => hvT (Subtype.ext h ▸ huT)
      have hu1 : u ∈ liftSym2 he := by change u ∈ S1.ends (Sum.inr ⟨e, he⟩); rw [hend]; simp
      have hv1 : v ∈ liftSym2 he := by change v ∈ S1.ends (Sum.inr ⟨e, he⟩); rw [hend]; simp
      exact ⟨u.1, (hmemT' u).mpr huT, v.1, fun h => hvT ((hmemT' v).mp h),
        sym2_eq_of_mem_mem huv ((mem_liftSym2 he u).mp hu1) ((mem_liftSym2 he v).mp hv1)⟩
  -- For any X ⊆ fc.verts, every edge of cutEdges M (T' ∪ X) outside the 8 cycle/attachment edges is in cutEdges M T'
  have hout_of_ext : ∀ (X : Finset V) (hX : X ⊆ fc.verts) (e : E),
      e ∈ cutEdges M (T' ∪ X) →
      e ∉ ({fc.ea, fc.eb, fc.ec, fc.ed, fc.eab, fc.ebc, fc.ecd, fc.eda} : Finset E) →
      ∃ he : ∀ w ∈ M.ends e, w ∉ fc.verts, Sum.inr ⟨e, he⟩ ∈ cutEdges S1 T := by
    intro X hX e he hnot8
    have hall := fc_outside_of_not8 M hcub hsimp fc e hnot8
    obtain ⟨u, hu, v, hv, hend⟩ := (mem_cutEdges_iff M (T' ∪ X) e).mp he
    have huT' : u ∈ T' := by
      rcases mem_union.mp hu with h | h
      · exact h
      · exact absurd (hX h) (hall u (by rw [hend]; simp))
    have hvT' : v ∉ T' := fun h => hv (mem_union_left _ h)
    exact ⟨hall, (hout_cross e hall).mp ((mem_cutEdges_iff M T' e).mpr ⟨u, huT', v, hvT', hend⟩)⟩
  -- Distinctness of the 4 cycle edges only (no giant 28-conjunct tuple!)
  have hcyc_ne : fc.eab ≠ fc.ebc ∧ fc.eab ≠ fc.ecd ∧ fc.eab ≠ fc.eda ∧
      fc.ebc ≠ fc.ecd ∧ fc.ecd ≠ fc.eda := by
    have hd := fc_edges_distinct M fc
    exact ⟨hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have ftt : ∀ {P Q R : Prop}, (P ↔ (Q ↔ ¬R)) → Q → R → P → False :=
    fun h hq hr hp => (h.mp hp).mp hq hr
  have fff : ∀ {P Q R : Prop}, (P ↔ (Q ↔ ¬R)) → ¬Q → ¬R → P → False :=
    fun h hq hr hp => hq ((h.mp hp).mpr hr)
  have ttf : ∀ {P Q R : Prop}, (P ↔ (Q ↔ ¬R)) → Q → ¬R → P :=
    fun h hq hr => h.mpr ⟨fun _ => hr, fun _ => hq⟩
  have tft : ∀ {P Q R : Prop}, (P ↔ (Q ↔ ¬R)) → ¬Q → R → P :=
    fun h hq hr => h.mpr ⟨fun h' => absurd h' hq, fun h' => absurd hr h'⟩
  have not_not_iff : ∀ {P Q : Prop}, ¬(P ↔ ¬Q) → (P ↔ Q) := fun h =>
    ⟨fun hp => by by_contra hq; exact h ⟨fun _ => hq, fun _ => hp⟩,
     fun hq => by by_contra hp; exact h ⟨fun h' => absurd h' hp, fun h' => absurd hq h'⟩⟩
  cases e0 with
  | inl i =>
    have hsub8 : ∀ (X : Finset V), X ⊆ fc.verts →
        cutEdges M (T' ∪ X) ⊆ {fc.ea, fc.eb, fc.ec, fc.ed, fc.eab, fc.ebc, fc.ecd, fc.eda} := by
      intro X hX e he
      by_contra hnot8
      obtain ⟨hall, hm⟩ := hout_of_ext X hX e he hnot8
      rw [he0_eq, mem_singleton] at hm
      cases hm
    -- Generic 2-cut killer: given X ⊆ fc.verts and 2 distinct cycle edges x1, x2, check the 8 booleans!
    have kill2 : ∀ (X : Finset V) (x1 x2 : E) (vIn vOut : V),
        X ⊆ fc.verts → x1 ≠ x2 → vIn ∈ X → vOut ∈ fc.verts → vOut ∉ X →
        (fc.ea ∈ cutEdges M (T' ∪ X) → fc.ea = x1 ∨ fc.ea = x2) →
        (fc.eb ∈ cutEdges M (T' ∪ X) → fc.eb = x1 ∨ fc.eb = x2) →
        (fc.ec ∈ cutEdges M (T' ∪ X) → fc.ec = x1 ∨ fc.ec = x2) →
        (fc.ed ∈ cutEdges M (T' ∪ X) → fc.ed = x1 ∨ fc.ed = x2) →
        (fc.eab ∈ cutEdges M (T' ∪ X) → fc.eab = x1 ∨ fc.eab = x2) →
        (fc.ebc ∈ cutEdges M (T' ∪ X) → fc.ebc = x1 ∨ fc.ebc = x2) →
        (fc.ecd ∈ cutEdges M (T' ∪ X) → fc.ecd = x1 ∨ fc.ecd = x2) →
        (fc.eda ∈ cutEdges M (T' ∪ X) → fc.eda = x1 ∨ fc.eda = x2) →
        x1 ∈ cutEdges M (T' ∪ X) → x2 ∈ cutEdges M (T' ∪ X) → False := by
      intro X x1 x2 vIn vOut hX hx12 hvIn hvOutV hvOutX h1 h2 h3 h4 h5 h6 h7 h8 hx1 hx2
      have hEq : cutEdges M (T' ∪ X) = {x1, x2} := by
        ext e; rw [mem_insert, mem_singleton]
        constructor
        · intro he
          have h8m := hsub8 X hX he
          simp only [mem_insert, mem_singleton] at h8m
          rcases h8m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact h1 he
          · exact h2 he
          · exact h3 he
          · exact h4 he
          · exact h5 he
          · exact h6 he
          · exact h7 he
          · exact h8 he
        · rintro (rfl | rfl) <;> assumption
      have hvOut_not : vOut ∉ T' ∪ X := fun hm => by
        rcases mem_union.mp hm with h | h
        · exact hT'out vOut h hvOutV
        · exact hvOutX h
      exact hno2 (T' ∪ X) ⟨vIn, mem_union_right _ hvIn⟩ ⟨vOut, mem_compl.mpr hvOut_not⟩
        (by rw [hEq, card_pair hx12])
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · have h0in : pa ∈ T ↔ pd ∉ T := h0cross.mp (by rw [he0_eq]; simp)
      have hbc_eq : pb ∈ T ↔ pc ∈ T := by
        have h1n : Sum.inl 1 ∉ cutEdges S1 T := by
          rw [he0_eq, mem_singleton]; intro h; have h10 : (1 : Fin 2) = 0 := Sum.inl.inj h; omega
        rw [h1cross] at h1n; exact not_not_iff h1n
      by_cases ha : pa ∈ T <;> by_cases hb : pb ∈ T
      · have hd : pd ∉ T := h0in.mp ha; have hc : pc ∈ T := hbc_eq.mp hb
        let X : Finset V := {fc.a, fc.b, fc.c}
        have hX : X ⊆ fc.verts := by intro z hz; simp only [X, FourCycleData.verts, mem_insert, mem_singleton] at hz ⊢; exact by rcases hz with rfl | rfl | rfl <;> simp
        obtain ⟨hea, heb, hec, hed, heab, hebc, hecd, heda⟩ := fc_cut_exact M fc T X hX
        have hmemA : fc.a ∈ X := by simp [X]
        have hmemB : fc.b ∈ X := by simp [X]
        have hmemC : fc.c ∈ X := by simp [X]
        have hmemD : fc.d ∉ X := by simp [X, fc.had.symm, fc.hbd.symm, fc.hcd.symm]
        exact kill2 X fc.ecd fc.eda fc.a fc.d hX hcyc_ne.2.2.2.2 hmemA (by simp [FourCycleData.verts]) hmemD
          (fun hp => False.elim (ftt hea ha hmemA hp)) (fun hp => False.elim (ftt heb hb hmemB hp))
          (fun hp => False.elim (ftt hec hc hmemC hp)) (fun hp => False.elim (fff hed hd hmemD hp))
          (fun hp => False.elim (ftt heab hmemA hmemB hp)) (fun hp => False.elim (ftt hebc hmemB hmemC hp))
          (fun _ => Or.inl rfl) (fun _ => Or.inr rfl)
          (ttf hecd hmemC hmemD) (tft heda hmemD hmemA)
      · have hd : pd ∉ T := h0in.mp ha; have hc : pc ∉ T := fun h => hb (hbc_eq.mpr h)
        let X : Finset V := {fc.a}
        have hX : X ⊆ fc.verts := by intro z hz; simp only [X, FourCycleData.verts, mem_insert, mem_singleton] at hz ⊢; exact by rcases hz with rfl; simp
        obtain ⟨hea, heb, hec, hed, heab, hebc, hecd, heda⟩ := fc_cut_exact M fc T X hX
        have hmemA : fc.a ∈ X := by simp [X]
        have hmemB : fc.b ∉ X := by simp [X, fc.hab.symm]
        have hmemC : fc.c ∉ X := by simp [X, fc.hac.symm]
        have hmemD : fc.d ∉ X := by simp [X, fc.had.symm]
        exact kill2 X fc.eab fc.eda fc.a fc.d hX hcyc_ne.2.2.1 hmemA (by simp [FourCycleData.verts]) hmemD
          (fun hp => False.elim (ftt hea ha hmemA hp)) (fun hp => False.elim (fff heb hb hmemB hp))
          (fun hp => False.elim (fff hec hc hmemC hp)) (fun hp => False.elim (fff hed hd hmemD hp))
          (fun _ => Or.inl rfl) (fun hp => False.elim (fff hebc hmemB hmemC hp))
          (fun hp => False.elim (fff hecd hmemC hmemD hp)) (fun _ => Or.inr rfl)
          (ttf heab hmemA hmemB) (tft heda hmemD hmemA)
      · have hd : pd ∈ T := by by_contra h; exact ha (h0in.mpr h)
        have hc : pc ∈ T := hbc_eq.mp hb
        let X : Finset V := {fc.b, fc.c, fc.d}
        have hX : X ⊆ fc.verts := by intro z hz; simp only [X, FourCycleData.verts, mem_insert, mem_singleton] at hz ⊢; exact by rcases hz with rfl | rfl | rfl <;> simp
        obtain ⟨hea, heb, hec, hed, heab, hebc, hecd, heda⟩ := fc_cut_exact M fc T X hX
        have hmemA : fc.a ∉ X := by simp [X, fc.hab, fc.hac, fc.had]
        have hmemB : fc.b ∈ X := by simp [X]
        have hmemC : fc.c ∈ X := by simp [X]
        have hmemD : fc.d ∈ X := by simp [X]
        exact kill2 X fc.eab fc.eda fc.d fc.a hX hcyc_ne.2.2.1 hmemD (by simp [FourCycleData.verts]) hmemA
          (fun hp => False.elim (fff hea ha hmemA hp)) (fun hp => False.elim (ftt heb hb hmemB hp))
          (fun hp => False.elim (ftt hec hc hmemC hp)) (fun hp => False.elim (ftt hed hd hmemD hp))
          (fun _ => Or.inl rfl) (fun hp => False.elim (ftt hebc hmemB hmemC hp))
          (fun hp => False.elim (ftt hecd hmemC hmemD hp)) (fun _ => Or.inr rfl)
          (tft heab hmemA hmemB) (ttf heda hmemD hmemA)
      · have hd : pd ∈ T := by by_contra h; exact ha (h0in.mpr h)
        have hc : pc ∉ T := fun h => hb (hbc_eq.mpr h)
        let X : Finset V := {fc.d}
        have hX : X ⊆ fc.verts := by intro z hz; simp only [X, FourCycleData.verts, mem_insert, mem_singleton] at hz ⊢; exact by rcases hz with rfl; simp
        obtain ⟨hea, heb, hec, hed, heab, hebc, hecd, heda⟩ := fc_cut_exact M fc T X hX
        have hmemA : fc.a ∉ X := by simp [X, fc.had]
        have hmemB : fc.b ∉ X := by simp [X, fc.hbd]
        have hmemC : fc.c ∉ X := by simp [X, fc.hcd]
        have hmemD : fc.d ∈ X := by simp [X]
        exact kill2 X fc.ecd fc.eda fc.d fc.a hX hcyc_ne.2.2.2.2 hmemD (by simp [FourCycleData.verts]) hmemA
          (fun hp => False.elim (fff hea ha hmemA hp)) (fun hp => False.elim (fff heb hb hmemB hp))
          (fun hp => False.elim (fff hec hc hmemC hp)) (fun hp => False.elim (ftt hed hd hmemD hp))
          (fun hp => False.elim (fff heab hmemA hmemB hp)) (fun hp => False.elim (fff hebc hmemB hmemC hp))
          (fun _ => Or.inl rfl) (fun _ => Or.inr rfl)
          (tft hecd hmemC hmemD) (ttf heda hmemD hmemA)
    · have h1in : pb ∈ T ↔ pc ∉ T := h1cross.mp (by rw [he0_eq]; simp)
      have had_eq : pa ∈ T ↔ pd ∈ T := by
        have h0n : Sum.inl 0 ∉ cutEdges S1 T := by
          rw [he0_eq, mem_singleton]; intro h; have h01 : (0 : Fin 2) = 1 := Sum.inl.inj h; omega
        rw [h0cross] at h0n; exact not_not_iff h0n
      by_cases hb : pb ∈ T <;> by_cases ha : pa ∈ T
      · have hc : pc ∉ T := h1in.mp hb; have hd : pd ∈ T := had_eq.mp ha
        let X : Finset V := {fc.a, fc.b, fc.d}
        have hX : X ⊆ fc.verts := by intro z hz; simp only [X, FourCycleData.verts, mem_insert, mem_singleton] at hz ⊢; exact by rcases hz with rfl | rfl | rfl <;> simp
        obtain ⟨hea, heb, hec, hed, heab, hebc, hecd, heda⟩ := fc_cut_exact M fc T X hX
        have hmemA : fc.a ∈ X := by simp [X]
        have hmemB : fc.b ∈ X := by simp [X]
        have hmemC : fc.c ∉ X := by simp [X, fc.hac.symm, fc.hbc.symm, fc.hcd]
        have hmemD : fc.d ∈ X := by simp [X]
        exact kill2 X fc.ebc fc.ecd fc.b fc.c hX hcyc_ne.2.2.2.1 hmemB (by simp [FourCycleData.verts]) hmemC
          (fun hp => False.elim (ftt hea ha hmemA hp)) (fun hp => False.elim (ftt heb hb hmemB hp))
          (fun hp => False.elim (fff hec hc hmemC hp)) (fun hp => False.elim (ftt hed hd hmemD hp))
          (fun hp => False.elim (ftt heab hmemA hmemB hp)) (fun _ => Or.inl rfl)
          (fun _ => Or.inr rfl) (fun hp => False.elim (ftt heda hmemD hmemA hp))
          (ttf hebc hmemB hmemC) (tft hecd hmemC hmemD)
      · have hc : pc ∉ T := h1in.mp hb; have hd : pd ∉ T := fun h => ha (had_eq.mpr h)
        let X : Finset V := {fc.b}
        have hX : X ⊆ fc.verts := by intro z hz; simp only [X, FourCycleData.verts, mem_insert, mem_singleton] at hz ⊢; exact by rcases hz with rfl; simp
        obtain ⟨hea, heb, hec, hed, heab, hebc, hecd, heda⟩ := fc_cut_exact M fc T X hX
        have hmemA : fc.a ∉ X := by simp [X, fc.hab]
        have hmemB : fc.b ∈ X := by simp [X]
        have hmemC : fc.c ∉ X := by simp [X, fc.hbc.symm]
        have hmemD : fc.d ∉ X := by simp [X, fc.hbd.symm]
        exact kill2 X fc.eab fc.ebc fc.b fc.c hX hcyc_ne.1 hmemB (by simp [FourCycleData.verts]) hmemC
          (fun hp => False.elim (fff hea ha hmemA hp)) (fun hp => False.elim (ftt heb hb hmemB hp))
          (fun hp => False.elim (fff hec hc hmemC hp)) (fun hp => False.elim (fff hed hd hmemD hp))
          (fun _ => Or.inl rfl) (fun _ => Or.inr rfl)
          (fun hp => False.elim (fff hecd hmemC hmemD hp)) (fun hp => False.elim (fff heda hmemD hmemA hp))
          (tft heab hmemA hmemB) (ttf hebc hmemB hmemC)
      · have hc : pc ∈ T := by by_contra h; exact hb (h1in.mpr h)
        have hd : pd ∈ T := had_eq.mp ha
        let X : Finset V := {fc.a, fc.c, fc.d}
        have hX : X ⊆ fc.verts := by intro z hz; simp only [X, FourCycleData.verts, mem_insert, mem_singleton] at hz ⊢; exact by rcases hz with rfl | rfl | rfl <;> simp
        obtain ⟨hea, heb, hec, hed, heab, hebc, hecd, heda⟩ := fc_cut_exact M fc T X hX
        have hmemA : fc.a ∈ X := by simp [X]
        have hmemB : fc.b ∉ X := by simp [X, fc.hab.symm, fc.hbc, fc.hbd]
        have hmemC : fc.c ∈ X := by simp [X]
        have hmemD : fc.d ∈ X := by simp [X]
        exact kill2 X fc.eab fc.ebc fc.c fc.b hX hcyc_ne.1 hmemC (by simp [FourCycleData.verts]) hmemB
          (fun hp => False.elim (ftt hea ha hmemA hp)) (fun hp => False.elim (fff heb hb hmemB hp))
          (fun hp => False.elim (ftt hec hc hmemC hp)) (fun hp => False.elim (ftt hed hd hmemD hp))
          (fun _ => Or.inl rfl) (fun _ => Or.inr rfl)
          (fun hp => False.elim (ftt hecd hmemC hmemD hp)) (fun hp => False.elim (ftt heda hmemD hmemA hp))
          (ttf heab hmemA hmemB) (tft hebc hmemB hmemC)
      · have hc : pc ∈ T := by by_contra h; exact hb (h1in.mpr h)
        have hd : pd ∉ T := fun h => ha (had_eq.mpr h)
        let X : Finset V := {fc.c}
        have hX : X ⊆ fc.verts := by intro z hz; simp only [X, FourCycleData.verts, mem_insert, mem_singleton] at hz ⊢; exact by rcases hz with rfl; simp
        obtain ⟨hea, heb, hec, hed, heab, hebc, hecd, heda⟩ := fc_cut_exact M fc T X hX
        have hmemA : fc.a ∉ X := by simp [X, fc.hac]
        have hmemB : fc.b ∉ X := by simp [X, fc.hbc]
        have hmemC : fc.c ∈ X := by simp [X]
        have hmemD : fc.d ∉ X := by simp [X, fc.hcd.symm]
        exact kill2 X fc.ebc fc.ecd fc.c fc.b hX hcyc_ne.2.2.2.1 hmemC (by simp [FourCycleData.verts]) hmemB
          (fun hp => False.elim (fff hea ha hmemA hp)) (fun hp => False.elim (fff heb hb hmemB hp))
          (fun hp => False.elim (ftt hec hc hmemC hp)) (fun hp => False.elim (fff hed hd hmemD hp))
          (fun hp => False.elim (fff heab hmemA hmemB hp)) (fun _ => Or.inl rfl)
          (fun _ => Or.inr rfl) (fun hp => False.elim (fff heda hmemD hmemA hp))
          (tft hebc hmemB hmemC) (ttf hecd hmemC hmemD)
  | inr e0' =>
    have h0not : pa ∈ T ↔ pd ∈ T := by
      have : Sum.inl 0 ∉ cutEdges S1 T := by rw [he0_eq, mem_singleton]; intro h; cases h
      rw [h0cross] at this; exact not_not_iff this
    have h1not : pb ∈ T ↔ pc ∈ T := by
      have : Sum.inl 1 ∉ cutEdges S1 T := by rw [he0_eq, mem_singleton]; intro h; cases h
      rw [h1cross] at this; exact not_not_iff this
    have he0_in : e0'.1 ∈ cutEdges M T' := (hout_cross e0'.1 e0'.2).mpr (by rw [he0_eq]; simp)
    have hsub9 : ∀ (X : Finset V), X ⊆ fc.verts →
        cutEdges M (T' ∪ X) ⊆ {e0'.1, fc.ea, fc.eb, fc.ec, fc.ed, fc.eab, fc.ebc, fc.ecd, fc.eda} := by
      intro X hX e he
      by_cases h8 : e ∈ ({fc.ea, fc.eb, fc.ec, fc.ed, fc.eab, fc.ebc, fc.ecd, fc.eda} : Finset E)
      · exact mem_insert_of_mem h8
      · obtain ⟨_, hm⟩ := hout_of_ext X hX e he h8
        rw [he0_eq, mem_singleton] at hm
        have heq : e = e0'.1 := congrArg Subtype.val (Sum.inr.inj hm)
        rw [heq]; exact mem_insert_self _ _
    have he0_ext : ∀ (X : Finset V), X ⊆ fc.verts → e0'.1 ∈ cutEdges M (T' ∪ X) := by
      intro X hX
      obtain ⟨u, huT', v, hvT', hend⟩ := (mem_cutEdges_iff M T' e0'.1).mp he0_in
      refine (mem_cutEdges_iff M (T' ∪ X) e0'.1).mpr ⟨u, mem_union_left _ huT', v, ?_, hend⟩
      intro hv; rcases mem_union.mp hv with h | h
      · exact hvT' h
      · exact e0'.2 v (by rw [hend]; simp) (hX h)
    have he0_ne_ab : e0'.1 ≠ fc.eab := fun h => e0'.2 fc.a (by rw [h, fc.heab]; simp) (by simp [FourCycleData.verts])
    have he0_ne_cd : e0'.1 ≠ fc.ecd := fun h => e0'.2 fc.c (by rw [h, fc.hecd]; simp) (by simp [FourCycleData.verts])
    by_cases ha : pa ∈ T <;> by_cases hb : pb ∈ T
    · have hd : pd ∈ T := h0not.mp ha; have hc : pc ∈ T := h1not.mp hb
      obtain ⟨hea, heb, hec, hed, heab, hebc, hecd, heda⟩ := fc_cut_exact M fc T fc.verts Subset.rfl
      have hma : fc.a ∈ fc.verts := by simp [FourCycleData.verts]
      have hmb : fc.b ∈ fc.verts := by simp [FourCycleData.verts]
      have hmc : fc.c ∈ fc.verts := by simp [FourCycleData.verts]
      have hmd : fc.d ∈ fc.verts := by simp [FourCycleData.verts]
      have heq : cutEdges M (T' ∪ fc.verts) = {e0'.1} := by
        ext e; rw [mem_singleton]; constructor
        · intro he; have h9 := hsub9 fc.verts Subset.rfl he
          simp only [mem_insert, mem_singleton] at h9
          rcases h9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rfl
          · exact False.elim (ftt hea ha hma he)
          · exact False.elim (ftt heb hb hmb he)
          · exact False.elim (ftt hec hc hmc he)
          · exact False.elim (ftt hed hd hmd he)
          · exact False.elim (ftt heab hma hmb he)
          · exact False.elim (ftt hebc hmb hmc he)
          · exact False.elim (ftt hecd hmc hmd he)
          · exact False.elim (ftt heda hmd hma he)
        · rintro rfl; exact he0_ext fc.verts Subset.rfl
      exact hno1 (T' ∪ fc.verts) (by rw [heq, card_singleton])
    · have hd : pd ∈ T := h0not.mp ha; have hc : pc ∉ T := fun h => hb (h1not.mpr h)
      let X : Finset V := {fc.a, fc.d}
      have hX : X ⊆ fc.verts := by intro z hz; simp only [X, FourCycleData.verts, mem_insert, mem_singleton] at hz ⊢; exact by rcases hz with rfl | rfl <;> simp
      obtain ⟨hea, heb, hec, hed, heab, hebc, hecd, heda⟩ := fc_cut_exact M fc T X hX
      have hma : fc.a ∈ X := by simp [X]
      have hmb : fc.b ∉ X := by simp [X, fc.hab.symm, fc.hbd]
      have hmc : fc.c ∉ X := by simp [X, fc.hac.symm, fc.hcd]
      have hmd : fc.d ∈ X := by simp [X]
      have heq : cutEdges M (T' ∪ X) = {e0'.1, fc.eab, fc.ecd} := by
        ext e; rw [mem_insert, mem_insert, mem_singleton]; constructor
        · intro he; have h9 := hsub9 X hX he
          simp only [mem_insert, mem_singleton] at h9
          rcases h9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact False.elim (ftt hea ha hma he)
          · exact False.elim (fff heb hb hmb he)
          · exact False.elim (fff hec hc hmc he)
          · exact False.elim (ftt hed hd hmd he)
          · exact Or.inr (Or.inl rfl)
          · exact False.elim (fff hebc hmb hmc he)
          · exact Or.inr (Or.inr rfl)
          · exact False.elim (ftt heda hmd hma he)
        · rintro (rfl | rfl | rfl)
          · exact he0_ext X hX
          · exact ttf heab hma hmb
          · exact tft hecd hmc hmd
      have hcard3 : (cutEdges M (T' ∪ X)).card = 3 := by
        rw [heq, card_insert_of_notMem (by simp [he0_ne_ab, he0_ne_cd]), card_pair hcyc_ne.2.1]
      have h2a : 2 ≤ (T' ∪ X).card := (card_pair fc.had) ▸ card_le_card (subset_union_right : X ⊆ T' ∪ X)
      have h2b : 2 ≤ (T' ∪ X)ᶜ.card := by
        have hsub : ({fc.b, fc.c} : Finset V) ⊆ (T' ∪ X)ᶜ := by
          intro z hz; rw [mem_compl]; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · intro hm; rcases mem_union.mp hm with h | h
            · exact hT'out fc.b h (by simp [FourCycleData.verts])
            · exact hmb h
          · intro hm; rcases mem_union.mp hm with h | h
            · exact hT'out fc.c h (by simp [FourCycleData.verts])
            · exact hmc h
        exact (card_pair fc.hbc) ▸ card_le_card hsub
      exact hno3 (T' ∪ X) h2a h2b hcard3
    · have hd : pd ∉ T := fun h => ha (h0not.mpr h); have hc : pc ∈ T := h1not.mp hb
      let X : Finset V := {fc.b, fc.c}
      have hX : X ⊆ fc.verts := by intro z hz; simp only [X, FourCycleData.verts, mem_insert, mem_singleton] at hz ⊢; exact by rcases hz with rfl | rfl <;> simp
      obtain ⟨hea, heb, hec, hed, heab, hebc, hecd, heda⟩ := fc_cut_exact M fc T X hX
      have hma : fc.a ∉ X := by simp [X, fc.hab, fc.hac]
      have hmb : fc.b ∈ X := by simp [X]
      have hmc : fc.c ∈ X := by simp [X]
      have hmd : fc.d ∉ X := by simp [X, fc.hbd.symm, fc.hcd.symm]
      have heq : cutEdges M (T' ∪ X) = {e0'.1, fc.eab, fc.ecd} := by
        ext e; rw [mem_insert, mem_insert, mem_singleton]; constructor
        · intro he; have h9 := hsub9 X hX he
          simp only [mem_insert, mem_singleton] at h9
          rcases h9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact False.elim (fff hea ha hma he)
          · exact False.elim (ftt heb hb hmb he)
          · exact False.elim (ftt hec hc hmc he)
          · exact False.elim (fff hed hd hmd he)
          · exact Or.inr (Or.inl rfl)
          · exact False.elim (ftt hebc hmb hmc he)
          · exact Or.inr (Or.inr rfl)
          · exact False.elim (fff heda hmd hma he)
        · rintro (rfl | rfl | rfl)
          · exact he0_ext X hX
          · exact tft heab hma hmb
          · exact ttf hecd hmc hmd
      have hcard3 : (cutEdges M (T' ∪ X)).card = 3 := by
        rw [heq, card_insert_of_notMem (by simp [he0_ne_ab, he0_ne_cd]), card_pair hcyc_ne.2.1]
      have h2a : 2 ≤ (T' ∪ X).card := (card_pair fc.hbc) ▸ card_le_card (subset_union_right : X ⊆ T' ∪ X)
      have h2b : 2 ≤ (T' ∪ X)ᶜ.card := by
        have hsub : ({fc.a, fc.d} : Finset V) ⊆ (T' ∪ X)ᶜ := by
          intro z hz; rw [mem_compl]; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · intro hm; rcases mem_union.mp hm with h | h
            · exact hT'out fc.a h (by simp [FourCycleData.verts])
            · exact hma h
          · intro hm; rcases mem_union.mp hm with h | h
            · exact hT'out fc.d h (by simp [FourCycleData.verts])
            · exact hmd h
        exact (card_pair fc.had) ▸ card_le_card hsub
      exact hno3 (T' ∪ X) h2a h2b hcard3
    · have hd : pd ∉ T := fun h => ha (h0not.mpr h); have hc : pc ∉ T := fun h => hb (h1not.mpr h)
      obtain ⟨hea, heb, hec, hed, heab, hebc, hecd, heda⟩ := fc_cut_exact M fc T ∅ (empty_subset _)
      have hma : fc.a ∉ (∅ : Finset V) := notMem_empty _
      have hmb : fc.b ∉ (∅ : Finset V) := notMem_empty _
      have hmc : fc.c ∉ (∅ : Finset V) := notMem_empty _
      have hmd : fc.d ∉ (∅ : Finset V) := notMem_empty _
      have heq : cutEdges M (T' ∪ ∅) = {e0'.1} := by
        ext e; rw [mem_singleton]; constructor
        · intro he; have h9 := hsub9 ∅ (empty_subset _) he
          simp only [mem_insert, mem_singleton] at h9
          rcases h9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rfl
          · exact False.elim (fff hea ha hma he)
          · exact False.elim (fff heb hb hmb he)
          · exact False.elim (fff hec hc hmc he)
          · exact False.elim (fff hed hd hmd he)
          · exact False.elim (fff heab hma hmb he)
          · exact False.elim (fff hebc hmb hmc he)
          · exact False.elim (fff hecd hmc hmd he)
          · exact False.elim (fff heda hmd hma he)
        · rintro rfl; exact he0_ext ∅ (empty_subset _)
      exact hno1 (T' ∪ ∅) (by rw [heq, card_singleton])

/-- Lift a 3-edge-coloring across a smoothed 4-cycle. -/
lemma lift_four_cycle_3EC {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (hcub : IsCubic M)
    (hsimp : ∀ e1 e2 : E, M.ends e1 = M.ends e2 → e1 = e2)
    (fc : FourCycleData M) (h3 : Has3EC (smoothFourCycle M fc)) :
    Has3EC M := by
  obtain ⟨c1, hc1⟩ := h3
  obtain ⟨k1, k2, k3, k4, ha_u, hb_u, hc_u, hd_u⟩ :=
    fin3_four_cycle_ext (c1 (Sum.inl 0)) (c1 (Sum.inl 1))
  have hinc := fc_incEdges_abcd M hcub hsimp fc
  have hd := fc_edges_distinct M fc
  let c : E → Fin 3 := fun e =>
    if e = fc.ea ∨ e = fc.ed then c1 (Sum.inl 0)
    else if e = fc.eb ∨ e = fc.ec then c1 (Sum.inl 1)
    else if e = fc.eab then k1
    else if e = fc.ebc then k2
    else if e = fc.ecd then k3
    else if e = fc.eda then k4
    else if h : ∀ w ∈ M.ends e, w ∉ fc.verts then c1 (Sum.inr ⟨e, h⟩)
    else 0
  have hca : c fc.ea = c1 (Sum.inl 0) := by simp [c]
  have hcd : c fc.ed = c1 (Sum.inl 0) := by simp [c]
  have hcb : c fc.eb = c1 (Sum.inl 1) := by simp [c, hd.1.symm, hd.2.2.2.2.1]
  have hcc : c fc.ec = c1 (Sum.inl 1) := by simp [c, hd.2.1.symm, hd.2.2.2.2.2.1]
  have hcab : c fc.eab = k1 := by
    simp [c, hd.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm]
  have hcbc : c fc.ebc = k2 := by
    simp [c, hd.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm]
  have hccd : c fc.ecd = k3 := by
    simp [c, hd.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm]
  have hcda : c fc.eda = k4 := by
    simp [c, hd.2.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm]
  have hcout : ∀ (e : E) (he : ∀ w ∈ M.ends e, w ∉ fc.verts), c e = c1 (Sum.inr ⟨e, he⟩) := by
    intro e he
    have h1 : e ≠ fc.ea := fun h => he fc.a (by rw [h, fc.hea]; simp) (by simp [FourCycleData.verts])
    have h2 : e ≠ fc.ed := fun h => he fc.d (by rw [h, fc.hed]; simp) (by simp [FourCycleData.verts])
    have h3 : e ≠ fc.eb := fun h => he fc.b (by rw [h, fc.heb]; simp) (by simp [FourCycleData.verts])
    have h4 : e ≠ fc.ec := fun h => he fc.c (by rw [h, fc.hec]; simp) (by simp [FourCycleData.verts])
    have h5 : e ≠ fc.eab := fun h => he fc.a (by rw [h, fc.heab]; simp) (by simp [FourCycleData.verts])
    have h6 : e ≠ fc.ebc := fun h => he fc.b (by rw [h, fc.hebc]; simp) (by simp [FourCycleData.verts])
    have h7 : e ≠ fc.ecd := fun h => he fc.c (by rw [h, fc.hecd]; simp) (by simp [FourCycleData.verts])
    have h8 : e ≠ fc.eda := fun h => he fc.d (by rw [h, fc.heda]; simp) (by simp [FourCycleData.verts])
    dsimp only [c]
    rw [if_neg (by tauto), if_neg (by tauto), if_neg h5, if_neg h6, if_neg h7, if_neg h8, dif_pos he]
  refine ⟨c, fun v => ?_⟩
  by_cases hv : v ∈ fc.verts
  · simp only [FourCycleData.verts, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · rw [hinc.1, image_insert, image_insert, image_singleton, hca, hcab, hcda]; exact ha_u
    · rw [hinc.2.1, image_insert, image_insert, image_singleton, hcb, hcab, hcbc]; exact hb_u
    · rw [hinc.2.2.1, image_insert, image_insert, image_singleton, hcc, hcbc, hccd]; exact hc_u
    · rw [hinc.2.2.2, image_insert, image_insert, image_singleton, hcd, hccd, hcda]; exact hd_u
  · rw [← hc1 ⟨v, hv⟩]
    ext col
    simp only [mem_image, incEdges, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨e, hev, rfl⟩
      by_cases h8 : e ∈ ({fc.ea, fc.eb, fc.ec, fc.ed, fc.eab, fc.ebc, fc.ecd, fc.eda} : Finset E)
      · simp only [mem_insert, mem_singleton] at h8
        rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hv' : v = fc.a' := by rw [fc.hea, Sym2.mem_iff] at hev; rcases hev with rfl | rfl; exact absurd (by simp [FourCycleData.verts]) hv; rfl
          exact ⟨Sum.inl 0, by simp [smoothFourCycle, Sym2.mem_iff, Subtype.ext_iff, hv'], hca.symm⟩
        · have hv' : v = fc.b' := by rw [fc.heb, Sym2.mem_iff] at hev; rcases hev with rfl | rfl; exact absurd (by simp [FourCycleData.verts]) hv; rfl
          exact ⟨Sum.inl 1, by simp [smoothFourCycle, Sym2.mem_iff, Subtype.ext_iff, hv'], hcb.symm⟩
        · have hv' : v = fc.c' := by rw [fc.hec, Sym2.mem_iff] at hev; rcases hev with rfl | rfl; exact absurd (by simp [FourCycleData.verts]) hv; rfl
          exact ⟨Sum.inl 1, by simp [smoothFourCycle, Sym2.mem_iff, Subtype.ext_iff, hv'], hcc.symm⟩
        · have hv' : v = fc.d' := by rw [fc.hed, Sym2.mem_iff] at hev; rcases hev with rfl | rfl; exact absurd (by simp [FourCycleData.verts]) hv; rfl
          exact ⟨Sum.inl 0, by simp [smoothFourCycle, Sym2.mem_iff, Subtype.ext_iff, hv'], hcd.symm⟩
        · rw [fc.heab, Sym2.mem_iff] at hev; rcases hev with rfl | rfl <;> exact absurd (by simp [FourCycleData.verts]) hv
        · rw [fc.hebc, Sym2.mem_iff] at hev; rcases hev with rfl | rfl <;> exact absurd (by simp [FourCycleData.verts]) hv
        · rw [fc.hecd, Sym2.mem_iff] at hev; rcases hev with rfl | rfl <;> exact absurd (by simp [FourCycleData.verts]) hv
        · rw [fc.heda, Sym2.mem_iff] at hev; rcases hev with rfl | rfl <;> exact absurd (by simp [FourCycleData.verts]) hv
      · have hall := fc_outside_of_not8 M hcub hsimp fc e h8
        exact ⟨Sum.inr ⟨e, hall⟩, (mem_liftSym2 hall ⟨v, hv⟩).mpr hev, (hcout e hall).symm⟩
    · rintro ⟨e, hev, rfl⟩
      cases e with
      | inl i =>
        fin_cases i
        · have hv' : v = fc.a' ∨ v = fc.d' := by
            have := hev; simp only [smoothFourCycle, Sym2.mem_iff, Subtype.ext_iff] at this; exact this
          rcases hv' with rfl | rfl
          · exact ⟨fc.ea, by rw [fc.hea]; simp, hca⟩
          · exact ⟨fc.ed, by rw [fc.hed]; simp, hcd⟩
        · have hv' : v = fc.b' ∨ v = fc.c' := by
            have := hev; simp only [smoothFourCycle, Sym2.mem_iff, Subtype.ext_iff] at this; exact this
          rcases hv' with rfl | rfl
          · exact ⟨fc.eb, by rw [fc.heb]; simp, hcb⟩
          · exact ⟨fc.ec, by rw [fc.hec]; simp, hcc⟩
      | inr e' =>
        exact ⟨e'.1, (mem_liftSym2 e'.2 ⟨v, hv⟩).mp hev, hcout e'.1 e'.2⟩

/-- Lift a Petersen isomorphism of `smoothFourCycle M fc` across the 4-cycle (handles BOTH good pairs and bad pairs!). -/
lemma lift_four_cycle_of_petersenIso {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (hcub : IsCubic M)
    (hsimp : ∀ e1 e2 : E, M.ends e1 = M.ends e2 → e1 = e2)
    (fc : FourCycleData M) (hiso : IsPetersenIso (smoothFourCycle M fc)) :
    HasPetCol M := by
  obtain ⟨ψ, χ, hχ⟩ := hiso
  let x : Fin 15 := χ (Sum.inl 0)
  let y : Fin 15 := χ (Sum.inl 1)
  have hinc := fc_incEdges_abcd M hcub hsimp fc
  have hd := fc_edges_distinct M fc
  by_cases hbad : pBadPair x y = false
  · -- Good pair: extend χ directly using pGood_four_cycle_ext!
    obtain ⟨k1, k2, k3, k4, wa, wb, wc, wd, ha_u, hb_u, hc_u, hd_u⟩ :=
      pGood_four_cycle_ext x y hbad
    have hc1 : ∀ u : {v : V // v ∉ fc.verts},
        (incEdges (smoothFourCycle M fc) u).image χ = pStar (ψ u) := by
      intro u; ext col
      simp only [mem_image, incEdges, mem_filter, mem_univ, true_and, pStar_iff_ends]
      constructor
      · rintro ⟨e, hu, rfl⟩
        have h1 : ψ u ∈ Sym2.map ψ ((smoothFourCycle M fc).ends e) := Sym2.mem_map.mpr ⟨u, hu, rfl⟩
        rw [hχ e, Sym2.mem_iff] at h1; exact h1.imp Eq.symm Eq.symm
      · intro hcol
        refine ⟨χ.symm col, ?_, χ.apply_symm_apply col⟩
        have h1 : ψ u ∈ Sym2.map ψ ((smoothFourCycle M fc).ends (χ.symm col)) := by
          rw [hχ (χ.symm col), χ.apply_symm_apply, Sym2.mem_iff]; exact hcol.imp Eq.symm Eq.symm
        rw [Sym2.mem_map] at h1; obtain ⟨w, hw, hwu⟩ := h1; exact ψ.injective hwu ▸ hw
    let c : E → Fin 15 := fun e =>
      if e = fc.ea ∨ e = fc.ed then x
      else if e = fc.eb ∨ e = fc.ec then y
      else if e = fc.eab then k1
      else if e = fc.ebc then k2
      else if e = fc.ecd then k3
      else if e = fc.eda then k4
      else if h : ∀ w ∈ M.ends e, w ∉ fc.verts then χ (Sum.inr ⟨e, h⟩)
      else 0
    have hca : c fc.ea = x := by simp [c]
    have hcd : c fc.ed = x := by simp [c]
    have hcb : c fc.eb = y := by simp [c, hd.1.symm, hd.2.2.2.2.1]
    have hcc : c fc.ec = y := by simp [c, hd.2.1.symm, hd.2.2.2.2.2.1]
    have hcab : c fc.eab = k1 := by
      simp [c, hd.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
        hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm]
    have hcbc : c fc.ebc = k2 := by
      simp [c, hd.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
        hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm]
    have hccd : c fc.ecd = k3 := by
      simp [c, hd.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
        hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
        hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm]
    have hcda : c fc.eda = k4 := by
      simp [c, hd.2.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
        hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
        hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
        hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm]
    have hcout : ∀ (e : E) (he : ∀ w ∈ M.ends e, w ∉ fc.verts), c e = χ (Sum.inr ⟨e, he⟩) := by
      intro e he
      have h1 : e ≠ fc.ea := fun h => he fc.a (by rw [h, fc.hea]; simp) (by simp [FourCycleData.verts])
      have h2 : e ≠ fc.ed := fun h => he fc.d (by rw [h, fc.hed]; simp) (by simp [FourCycleData.verts])
      have h3 : e ≠ fc.eb := fun h => he fc.b (by rw [h, fc.heb]; simp) (by simp [FourCycleData.verts])
      have h4 : e ≠ fc.ec := fun h => he fc.c (by rw [h, fc.hec]; simp) (by simp [FourCycleData.verts])
      have h5 : e ≠ fc.eab := fun h => he fc.a (by rw [h, fc.heab]; simp) (by simp [FourCycleData.verts])
      have h6 : e ≠ fc.ebc := fun h => he fc.b (by rw [h, fc.hebc]; simp) (by simp [FourCycleData.verts])
      have h7 : e ≠ fc.ecd := fun h => he fc.c (by rw [h, fc.hecd]; simp) (by simp [FourCycleData.verts])
      have h8 : e ≠ fc.eda := fun h => he fc.d (by rw [h, fc.heda]; simp) (by simp [FourCycleData.verts])
      dsimp only [c]
      rw [if_neg (by tauto), if_neg (by tauto), if_neg h5, if_neg h6, if_neg h7, if_neg h8, dif_pos he]
    refine ⟨c, fun v => ?_⟩
    by_cases hv : v ∈ fc.verts
    · simp only [FourCycleData.verts, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨wa, by rw [hinc.1, image_insert, image_insert, image_singleton, hca, hcab, hcda]; exact ha_u⟩
      · exact ⟨wb, by rw [hinc.2.1, image_insert, image_insert, image_singleton, hcb, hcab, hcbc]; exact hb_u⟩
      · exact ⟨wc, by rw [hinc.2.2.1, image_insert, image_insert, image_singleton, hcc, hcbc, hccd]; exact hc_u⟩
      · exact ⟨wd, by rw [hinc.2.2.2, image_insert, image_insert, image_singleton, hcd, hccd, hcda]; exact hd_u⟩
    · refine ⟨ψ ⟨v, hv⟩, ?_⟩
      rw [← hc1 ⟨v, hv⟩]
      ext col
      simp only [mem_image, incEdges, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨e, hev, rfl⟩
        by_cases h8 : e ∈ ({fc.ea, fc.eb, fc.ec, fc.ed, fc.eab, fc.ebc, fc.ecd, fc.eda} : Finset E)
        · simp only [mem_insert, mem_singleton] at h8
          rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · have hv' : v = fc.a' := by rw [fc.hea, Sym2.mem_iff] at hev; rcases hev with rfl | rfl; exact absurd (by simp [FourCycleData.verts]) hv; rfl
            exact ⟨Sum.inl 0, by simp [smoothFourCycle, Sym2.mem_iff, Subtype.ext_iff, hv'], hca.symm⟩
          · have hv' : v = fc.b' := by rw [fc.heb, Sym2.mem_iff] at hev; rcases hev with rfl | rfl; exact absurd (by simp [FourCycleData.verts]) hv; rfl
            exact ⟨Sum.inl 1, by simp [smoothFourCycle, Sym2.mem_iff, Subtype.ext_iff, hv'], hcb.symm⟩
          · have hv' : v = fc.c' := by rw [fc.hec, Sym2.mem_iff] at hev; rcases hev with rfl | rfl; exact absurd (by simp [FourCycleData.verts]) hv; rfl
            exact ⟨Sum.inl 1, by simp [smoothFourCycle, Sym2.mem_iff, Subtype.ext_iff, hv'], hcc.symm⟩
          · have hv' : v = fc.d' := by rw [fc.hed, Sym2.mem_iff] at hev; rcases hev with rfl | rfl; exact absurd (by simp [FourCycleData.verts]) hv; rfl
            exact ⟨Sum.inl 0, by simp [smoothFourCycle, Sym2.mem_iff, Subtype.ext_iff, hv'], hcd.symm⟩
          · rw [fc.heab, Sym2.mem_iff] at hev; rcases hev with rfl | rfl <;> exact absurd (by simp [FourCycleData.verts]) hv
          · rw [fc.hebc, Sym2.mem_iff] at hev; rcases hev with rfl | rfl <;> exact absurd (by simp [FourCycleData.verts]) hv
          · rw [fc.hecd, Sym2.mem_iff] at hev; rcases hev with rfl | rfl <;> exact absurd (by simp [FourCycleData.verts]) hv
          · rw [fc.heda, Sym2.mem_iff] at hev; rcases hev with rfl | rfl <;> exact absurd (by simp [FourCycleData.verts]) hv
        · have hall := fc_outside_of_not8 M hcub hsimp fc e h8
          exact ⟨Sum.inr ⟨e, hall⟩, (mem_liftSym2 hall ⟨v, hv⟩).mpr hev, (hcout e hall).symm⟩
      · rintro ⟨e, hev, rfl⟩
        cases e with
        | inl i =>
          fin_cases i
          · have hv' : v = fc.a' ∨ v = fc.d' := by
              have := hev; simp only [smoothFourCycle, Sym2.mem_iff, Subtype.ext_iff] at this; exact this
            rcases hv' with rfl | rfl
            · exact ⟨fc.ea, by rw [fc.hea]; simp, hca⟩
            · exact ⟨fc.ed, by rw [fc.hed]; simp, hcd⟩
          · have hv' : v = fc.b' ∨ v = fc.c' := by
              have := hev; simp only [smoothFourCycle, Sym2.mem_iff, Subtype.ext_iff] at this; exact this
            rcases hv' with rfl | rfl
            · exact ⟨fc.eb, by rw [fc.heb]; simp, hcb⟩
            · exact ⟨fc.ec, by rw [fc.hec]; simp, hcc⟩
        | inr e' =>
          exact ⟨e'.1, (mem_liftSym2 e'.2 ⟨v, hv⟩).mp hev, hcout e'.1 e'.2⟩
  · -- Bad pair: show S2 = smoothFourCycle M fc.rotate has a 3-edge-coloring via swapCols_valid!
    have hbad_true : pBadPair x y = true := Bool.eq_true_of_not_eq_false hbad
    have hx_ends : s((pEdgeEnds x).1, (pEdgeEnds x).2) =
        s(ψ ⟨fc.a', fc.ha'_out⟩, ψ ⟨fc.d', fc.hd'_out⟩) := by
      have h0 := hχ (Sum.inl 0)
      simpa [smoothFourCycle, Sym2.map_mk] using h0.symm
    obtain ⟨fv, fe, hfa', hfd', hfx, hfends, hfbad⟩ :=
      pAut_oriented_edge x (ψ ⟨fc.a', fc.ha'_out⟩) (ψ ⟨fc.d', fc.hd'_out⟩) hx_ends
    let e2 : Fin 15 := fe y
    have hbad0 : pBadPair 0 e2 = true := by
      rw [← hfx, hfbad x y, hbad_true]
    have hy_ends : s((pEdgeEnds e2).1, (pEdgeEnds e2).2) =
        s(fv (ψ ⟨fc.b', fc.hb'_out⟩), fv (ψ ⟨fc.c', fc.hc'_out⟩)) := by
      rw [hfends y]
      have h1 := congrArg (Sym2.map fv) (hχ (Sum.inl 1))
      simpa [smoothFourCycle, Sym2.map_mk] using h1.symm
    let u2 : Fin 10 := fv (ψ ⟨fc.b', fc.hb'_out⟩)
    let v2 : Fin 10 := fv (ψ ⟨fc.c', fc.hc'_out⟩)
    have hcol_ex : ∃ col : Fin 15 → Fin 3, checkSwap3EC e2 u2 v2 col = true := by
      rcases pBadPair_zero_cases e2 hbad0 with he2 | he2
      · rw [he2] at hy_ends ⊢
        change s((3 : Fin 10), (8 : Fin 10)) = s(u2, v2) at hy_ends
        rw [Sym2.eq_iff] at hy_ends
        rcases hy_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨swapCol8A, by rw [← h1, ← h2]; exact swapCols_valid.1⟩
        · exact ⟨swapCol8B, by rw [← h1, ← h2]; exact swapCols_valid.2.1⟩
      · rw [he2] at hy_ends ⊢
        change s((7 : Fin 10), (9 : Fin 10)) = s(u2, v2) at hy_ends
        rw [Sym2.eq_iff] at hy_ends
        rcases hy_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨swapCol12A, by rw [← h1, ← h2]; exact swapCols_valid.2.2.1⟩
        · exact ⟨swapCol12B, by rw [← h1, ← h2]; exact swapCols_valid.2.2.2⟩
    obtain ⟨col, hcol⟩ := hcol_ex
    -- Transport col to S2 = smoothFourCycle M fc.rotate!
    have hverts_eq : fc.rotate.verts = fc.verts := by
      ext z; simp [FourCycleData.rotate, FourCycleData.verts]; tauto
    let eV : {v : V // v ∉ fc.rotate.verts} ≃ {v : V // v ∉ fc.verts} :=
      ⟨fun v => ⟨v.1, hverts_eq ▸ v.2⟩, fun v => ⟨v.1, hverts_eq.symm ▸ v.2⟩,
       fun _ => rfl, fun _ => rfl⟩
    let eE : (Fin 2 ⊕ {e : E // ∀ w ∈ M.ends e, w ∉ fc.rotate.verts}) ≃
        (Fin 2 ⊕ {e : E // ∀ w ∈ M.ends e, w ∉ fc.verts}) :=
      Equiv.sumCongr (Equiv.refl (Fin 2))
        ⟨fun e => ⟨e.1, fun w hw => hverts_eq ▸ e.2 w hw⟩,
         fun e => ⟨e.1, fun w hw => hverts_eq.symm ▸ e.2 w hw⟩,
         fun _ => rfl, fun _ => rfl⟩
    let ψ2 : {v : V // v ∉ fc.rotate.verts} ≃ Fin 10 := (eV.trans ψ).trans fv
    let χ2 : (Fin 2 ⊕ {e : E // ∀ w ∈ M.ends e, w ∉ fc.rotate.verts}) ≃ Fin 15 := (eE.trans χ).trans fe
    have hχ2_0 : χ2 (Sum.inl 0) = 0 := hfx
    have hχ2_1 : χ2 (Sum.inl 1) = e2 := rfl
    have hχ2_ends : ∀ e, Sym2.map ψ2 ((smoothFourCycle M fc.rotate).ends e) =
        pSwappedEnd e2 u2 v2 (χ2 e) := by
      intro e
      cases e with
      | inl i =>
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl
        · rw [hχ2_0]; simp only [pSwappedEnd, ↓reduceIte]
          change Sym2.map ψ2 s(⟨fc.b', _⟩, ⟨fc.a', _⟩) = s(0, u2)
          rw [Sym2.map_mk]
          have ha0 : ψ2 ⟨fc.a', fc.rotate.hd'_out⟩ = 0 := hfa'
          have hb0 : ψ2 ⟨fc.b', fc.rotate.ha'_out⟩ = u2 := rfl
          rw [ha0, hb0, Sym2.eq_swap]
        · have he2_ne0 : e2 ≠ 0 := by rcases pBadPair_zero_cases e2 hbad0 with h | h <;> simp [h]
          rw [hχ2_1]; simp only [pSwappedEnd, if_neg he2_ne0, ↓reduceIte]
          change Sym2.map ψ2 s(⟨fc.c', _⟩, ⟨fc.d', _⟩) = s(1, v2)
          rw [Sym2.map_mk]
          have hd0 : ψ2 ⟨fc.d', fc.rotate.hc'_out⟩ = 1 := hfd'
          have hc0 : ψ2 ⟨fc.c', fc.rotate.hb'_out⟩ = v2 := rfl
          rw [hd0, hc0, Sym2.eq_swap]
      | inr e' =>
        have hne0 : χ2 (Sum.inr e') ≠ 0 := by
          rw [← hχ2_0]; intro h; have h' := χ2.injective h; cases h'
        have hne2 : χ2 (Sum.inr e') ≠ e2 := by
          rw [← hχ2_1]; intro h; have h' := χ2.injective h; cases h'
        simp only [pSwappedEnd, if_neg hne0, if_neg hne2]
        have hstep1 : Sym2.map ψ2 ((smoothFourCycle M fc.rotate).ends (Sum.inr e')) =
            Sym2.map fv (Sym2.map ψ ((smoothFourCycle M fc).ends (eE (Sum.inr e')))) := by
          have hlift : Sym2.map eV ((smoothFourCycle M fc.rotate).ends (Sum.inr e')) =
              (smoothFourCycle M fc).ends (eE (Sum.inr e')) := by
            apply Sym2.map.injective Subtype.val_injective
            rw [Sym2.map_map]
            change Sym2.map Subtype.val (liftSym2 e'.2) =
              Sym2.map Subtype.val (liftSym2 (fun w hw => hverts_eq ▸ e'.2 w hw))
            rw [map_val_liftSym2, map_val_liftSym2]
            rfl
          change Sym2.map (fv ∘ ψ ∘ eV) _ = _
          rw [← Sym2.map_map, ← Sym2.map_map, hlift]
        rw [hstep1, hχ (eE (Sum.inr e')), Sym2.map_mk, ← hfends]
        rfl
    have hS2_3ec : Has3EC (smoothFourCycle M fc.rotate) := by
      refine ⟨fun e => col (χ2 e), fun v => ?_⟩
      ext c0
      simp only [mem_image, incEdges, mem_filter, mem_univ, true_and, iff_true]
      simp only [checkSwap3EC, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq] at hcol
      obtain ⟨e', _, he'mem, he'col⟩ := hcol (ψ2 v) (List.mem_finRange _) c0 (List.mem_finRange _)
      refine ⟨χ2.symm e', ?_, by rw [χ2.apply_symm_apply, he'col]⟩
      have hm : ψ2 v ∈ Sym2.map ψ2 ((smoothFourCycle M fc.rotate).ends (χ2.symm e')) := by
        rw [hχ2_ends, χ2.apply_symm_apply]; exact he'mem
      rw [Sym2.mem_map] at hm
      obtain ⟨u, hu, huv⟩ := hm
      exact ψ2.injective huv ▸ hu
    exact hasPetCol_of_has3EC M (lift_four_cycle_3EC M hcub hsimp fc.rotate hS2_3ec)

end PetH2


namespace PetH2
namespace G5

open Finset

inductive CTree : Type
  | P
  | L (c0 c1 : ℕ)
  | D (u : ℕ)
  | F (u v : ℕ) (t : CTree)
  | S (u v : ℕ) (tYes tNo : CTree)
  | Y (u v1 : ℕ) (vs : List ℕ) (tYes tNo : CTree)

def bit (m i : ℕ) : Bool := (m >>> i) &&& 1 == 1
def row (adj u : ℕ) : ℕ := (adj >>> (16 * u)) &&& 65535
def degOf (deg u : ℕ) : ℕ := (deg >>> (2 * u)) &&& 3
def partner (c u : ℕ) : ℕ := (c >>> (4 * u)) &&& 15
def addE (adj u v : ℕ) : ℕ := adj ||| (1 <<< (16 * u + v)) ||| (1 <<< (16 * v + u))
def addD (deg u v : ℕ) : ℕ := deg + (1 <<< (2 * u)) + (1 <<< (2 * v))

def orNbrs (adj mask : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
    let acc' := if bit mask k then acc ||| row adj k else acc
    orNbrs adj mask k acc'

def forbidOf (no5 : Bool) (n adj forb u : ℕ) : ℕ :=
  let m1 := row adj u
  let m2 := orNbrs adj m1 n 0
  let m3 := orNbrs adj m2 n 0
  let base := m1 ||| m2 ||| m3 ||| row forb u ||| (1 <<< u)
  if no5 then base ||| orNbrs adj m3 n 0 else base

def countValid (deg fmask : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (if degOf deg k < 3 && !(bit fmask k) then 1 else 0) + countValid deg fmask k

def checkLeafGo (n adj c0 c1 : ℕ) : ℕ → Bool
  | 0 => true
  | u + 1 =>
    let v0 := partner c0 u
    let v1 := partner c1 u
    decide (v0 < n && v1 < n && v0 != v1) &&
    partner c0 v0 == u && partner c1 v1 == u &&
    bit (row adj u) v0 && bit (row adj u) v1 &&
    checkLeafGo n adj c0 c1 u

def addForbs (forb u : ℕ) : List ℕ → ℕ
  | [] => forb
  | v :: vs => addForbs (addE forb u v) u vs

def allEqRow (n adj forb u v1 : ℕ) : List ℕ → Bool
  | [] => true
  | v :: vs =>
    decide (v < n && u != v) &&
    row adj v == row adj v1 && row forb v == row forb v1 &&
    allEqRow n adj forb u v1 vs

def petTarget : ℕ :=
  [14, 49, 193, 769, 322, 642, 532, 292, 152, 104].zipIdx.foldl (fun acc p => acc ||| (p.1 <<< (16 * p.2))) 0

def checkTree (isPet no5 : Bool) (n : ℕ) (adj deg forb : ℕ) : CTree → Bool
  | .P => isPet && adj == petTarget && deg == ((1 <<< (2 * n)) - 1)
  | .L c0 c1 => (!isPet) && deg == ((1 <<< (2 * n)) - 1) && checkLeafGo n adj c0 c1 n
  | .D u =>
    decide (u < n) && degOf deg u < 3 &&
    countValid deg (forbidOf no5 n adj forb u) n < 3 - degOf deg u
  | .F u v t =>
    let fm := forbidOf no5 n adj forb u
    decide (u < n && v < n && u != v) &&
    degOf deg u < 3 && degOf deg v < 3 &&
    !(bit (row adj u) v) &&
    countValid deg (fm ||| (1 <<< v)) n < 3 - degOf deg u &&
    checkTree isPet no5 n (addE adj u v) (addD deg u v) forb t
  | .S u v tYes tNo =>
    decide (u < n && v < n && u != v) &&
    degOf deg u < 3 && degOf deg v < 3 &&
    !(bit (row adj u) v) &&
    checkTree isPet no5 n (addE adj u v) (addD deg u v) forb tYes &&
    checkTree isPet no5 n adj deg (addE forb u v) tNo
  | .Y u v1 vs tYes tNo =>
    decide (u < n && v1 < n && u != v1) &&
    degOf deg u < 3 && degOf deg v1 < 3 &&
    !(bit (row adj u) v1) &&
    allEqRow n adj forb u v1 vs &&
    checkTree isPet no5 n (addE adj u v1) (addD deg u v1) forb tYes &&
    checkTree isPet no5 n adj deg (addForbs (addE forb u v1) u vs) tNo

def edgesA (es : List (ℕ × ℕ)) : ℕ := es.foldl (fun a p => addE a p.1 p.2) 0
def edgesD (es : List (ℕ × ℕ)) : ℕ := es.foldl (fun d p => addD d p.1 p.2) 0

def bfs10Edges : List (ℕ × ℕ) := [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9)]
def c5Base : List (ℕ × ℕ) := [(0,1),(1,2),(2,3),(3,4),(4,0),(0,5),(1,6),(2,7),(3,8),(4,9)]
def c5NoChord : List (ℕ × ℕ) := [(5,7),(6,8),(7,9),(8,5),(9,6)]
def g6Base : List (ℕ × ℕ) := [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13)]

def initA (extra : List (ℕ × ℕ)) : ℕ := edgesA (bfs10Edges ++ extra)
def initD (extra : List (ℕ × ℕ)) : ℕ := edgesD (bfs10Edges ++ extra)

/- ### Low-level bit lemmas -/

lemma bit_eq_testBit (m i : ℕ) : bit m i = m.testBit i := by
  unfold bit
  rw [Nat.testBit, Nat.and_one_is_mod]
  have hlt : (m >>> i) % 2 < 2 := Nat.mod_lt _ (by omega)
  cases h : ((m >>> i) % 2) with
  | zero => simp [h]
  | succ k =>
    have hk : k = 0 := by omega
    subst hk; simp [h]

lemma one_testBit_succ (d : ℕ) : (1 : ℕ).testBit (d + 1) = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hlt : 1 < 2 ^ (d + 1) := Nat.one_lt_pow (Nat.succ_ne_zero d) (by omega)
  rw [Nat.div_eq_of_lt hlt]; simp

lemma testBit_one_shiftLeft (a b : ℕ) : (1 <<< a).testBit b = decide (a = b) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a = b
  · subst h; simp
  · by_cases hle : a ≤ b
    · have h1 : (1 : ℕ).testBit (b - a) = false := by
        cases hd : (b - a) with
        | zero => omega
        | succ d => exact one_testBit_succ d
      simp [h, hle, h1]
    · simp [h, hle]

lemma testBit_65535 (v : ℕ) (hv : v < 16) : (65535 : ℕ).testBit v = true := by
  have hall : ∀ k : Fin 16, (65535 : ℕ).testBit k.1 = true := by decide +kernel
  exact hall ⟨v, hv⟩

lemma bit_row (adj u v : ℕ) (hv : v < 16) :
    bit (row adj u) v = adj.testBit (16 * u + v) := by
  rw [bit_eq_testBit, row, Nat.testBit_and, Nat.testBit_shiftRight, testBit_65535 v hv, Bool.and_true]

lemma bit_or (a b i : ℕ) : bit (a ||| b) i = (bit a i || bit b i) := by
  simp [bit_eq_testBit, Nat.testBit_or]

lemma bit_zero (i : ℕ) : bit 0 i = false := by
  simp [bit_eq_testBit]

lemma row_zero (u : ℕ) : row 0 u = 0 := by
  simp [row]

lemma bit_row_addE (adj u v i j : ℕ) (hu : u < 16) (hv : v < 16) (hj : j < 16) :
    bit (row (addE adj u v) i) j =
      (bit (row adj i) j || (decide (i = u) && decide (j = v)) || (decide (i = v) && decide (j = u))) := by
  rw [bit_row _ _ _ hj, bit_row _ _ _ hj, addE, Nat.testBit_or, Nat.testBit_or,
      testBit_one_shiftLeft, testBit_one_shiftLeft]
  have h1 : decide (16 * u + v = 16 * i + j) = (decide (i = u) && decide (j = v)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  have h2 : decide (16 * v + u = 16 * i + j) = (decide (i = v) && decide (j = u)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  rw [h1, h2]
lemma degOf_eq_div_mod (deg i : ℕ) : degOf deg i = (deg / 4 ^ i) % 4 := by
  unfold degOf
  rw [Nat.shiftRight_eq_div_pow, show (2 : ℕ) ^ (2 * i) = 4 ^ i by rw [pow_mul]; rfl]
  change (deg / 4 ^ i) &&& (2 ^ 2 - 1) = (deg / 4 ^ i) % 4
  rw [Nat.and_two_pow_sub_one_eq_mod]

lemma degOf_add_pow (deg u i : ℕ) (hu : degOf deg u < 3) :
    degOf (deg + (1 <<< (2 * u))) i = degOf deg i + (if i = u then 1 else 0) := by
  rw [degOf_eq_div_mod, degOf_eq_div_mod]
  rw [degOf_eq_div_mod] at hu
  rw [Nat.shiftLeft_eq, one_mul, show (2 : ℕ) ^ (2 * u) = 4 ^ u by rw [pow_mul]; rfl]
  by_cases hiu : i = u
  · subst hiu
    simp only [↓reduceIte]
    have hpos : 0 < 4 ^ i := by positivity
    rw [Nat.add_div_right _ hpos]
    omega
  · simp only [hiu, ↓reduceIte, add_zero]
    rcases lt_or_gt_of_ne hiu with hlt | hgt
    · have hpow : 4 ^ u = 4 ^ i * (4 * 4 ^ (u - i - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [hpow, Nat.add_mul_div_left _ _ (by positivity : 0 < 4 ^ i)]
      omega
    · have hpow : 4 ^ i = 4 ^ u * 4 * 4 ^ (i - u - 1) := by
        rw [mul_assoc, ← pow_succ', ← pow_add]; congr 1; omega
      have hpos1 : 0 < 4 ^ u := by positivity
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_div_right _ hpos1]
      have hq : (deg / 4 ^ u + 1) / 4 = (deg / 4 ^ u) / 4 := by omega
      rw [hq]

lemma degOf_addD (deg u v i : ℕ) (hu : degOf deg u < 3) (hv : degOf deg v < 3) (huv : u ≠ v) :
    degOf (addD deg u v) i = degOf deg i + (if i = u then 1 else 0) + (if i = v then 1 else 0) := by
  unfold addD
  have hv' : degOf (deg + (1 <<< (2 * u))) v < 3 := by
    rw [degOf_add_pow deg u v hu, if_neg huv.symm, add_zero]; exact hv
  rw [degOf_add_pow (deg + (1 <<< (2 * u))) v i hv', degOf_add_pow deg u i hu]

lemma degOf_fullDeg (n i : ℕ) (hi : i < n) :
    degOf ((1 <<< (2 * n)) - 1) i = 3 := by
  rw [degOf_eq_div_mod, Nat.shiftLeft_eq, one_mul, show (2 : ℕ) ^ (2 * n) = 4 ^ n by rw [pow_mul]; rfl]
  have hpow : 4 ^ n = 4 ^ i * 4 ^ (n - i) := by rw [← pow_add]; congr 1; omega
  have h1 : 1 ≤ 4 ^ (n - i) := Nat.one_le_pow _ _ (by omega)
  have h4 : 4 ∣ 4 ^ (n - i) := dvd_pow_self 4 (by omega)
  have hpos : 0 < 4 ^ i := by positivity
  have hdiv : (4 ^ n - 1) / 4 ^ i = 4 ^ (n - i) - 1 := by
    have hsplit : 4 ^ n - 1 = 4 ^ i * (4 ^ (n - i) - 1) + (4 ^ i - 1) := by
      have : 4 ^ i * (4 ^ (n - i) - 1) + 4 ^ i = 4 ^ i * 4 ^ (n - i) := by
        rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (by omega))]
      omega
    rw [hsplit, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), add_zero]
  rw [hdiv]
  obtain ⟨k, hk⟩ := h4
  have hkpos : 1 ≤ k := by omega
  omega

lemma orNbrs_bit (adj mask : ℕ) : ∀ (k acc j : ℕ),
    bit (orNbrs adj mask k acc) j = true ↔
      bit acc j = true ∨ ∃ t < k, bit mask t = true ∧ bit (row adj t) j = true := by
  intro k
  induction k with
  | zero => intro acc j; simp [orNbrs]
  | succ k ih =>
    intro acc j
    unfold orNbrs
    rw [ih]
    by_cases hmk : bit mask k = true
    · simp only [hmk, ↓reduceIte, bit_or, Bool.or_eq_true]
      constructor
      · rintro ((ha | hk) | ⟨t, ht, hmt, hrt⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨k, Nat.lt_succ_self k, hmk, hk⟩
        · exact Or.inr ⟨t, Nat.lt_succ_of_lt ht, hmt, hrt⟩
      · rintro (ha | ⟨t, ht, hmt, hrt⟩)
        · exact Or.inl (Or.inl ha)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
          · exact Or.inr ⟨t, hlt, hmt, hrt⟩
          · exact Or.inl (Or.inr hrt)
    · have hmkf : bit mask k = false := Bool.eq_false_iff.mpr hmk
      simp only [hmkf, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (ha | ⟨t, ht, hmt, hrt⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨t, Nat.lt_succ_of_lt ht, hmt, hrt⟩
      · rintro (ha | ⟨t, ht, hmt, hrt⟩)
        · exact Or.inl ha
        · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
          · exact Or.inr ⟨t, hlt, hmt, hrt⟩
          · exact absurd hmt hmk

lemma countValid_eq_card (n deg fmask : ℕ) : ∀ k ≤ n,
    countValid deg fmask k =
      (Finset.univ.filter (fun v : Fin n => v.1 < k ∧ degOf deg v.1 < 3 ∧ bit fmask v.1 = false)).card := by
  intro k
  induction k with
  | zero => intro _; simp [countValid]
  | succ k ih =>
    intro hk
    unfold countValid
    rw [ih (by omega)]
    let S0 := Finset.univ.filter (fun v : Fin n => v.1 < k ∧ degOf deg v.1 < 3 ∧ bit fmask v.1 = false)
    let S1 := Finset.univ.filter (fun v : Fin n => v.1 < k + 1 ∧ degOf deg v.1 < 3 ∧ bit fmask v.1 = false)
    let vk : Fin n := ⟨k, hk⟩
    by_cases hok : degOf deg k < 3 ∧ bit fmask k = false
    · have hcond : (decide (degOf deg k < 3) && !bit fmask k) = true := by simp [hok.1, hok.2]
      rw [if_pos (by simpa using hcond)]
      have hS1 : S1 = insert vk S0 := by
        ext v; simp only [S1, S0, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, vk]
        constructor
        · rintro ⟨hv, hd, hf⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | heq
          · exact Or.inr ⟨hlt, hd, hf⟩
          · exact Or.inl heq
        · rintro (heq | ⟨hlt, hd, hf⟩)
          · rw [heq]; exact ⟨Nat.lt_succ_self k, hok.1, hok.2⟩
          · exact ⟨Nat.lt_succ_of_lt hlt, hd, hf⟩
      change 1 + S0.card = S1.card
      rw [hS1, card_insert_of_notMem (by simp [S0, vk]), add_comm]
    · have hcond : ¬ (degOf deg k < 3 ∧ !bit fmask k = true) := by
        intro ⟨h1, h2⟩; exact hok ⟨h1, by simpa using h2⟩
      rw [if_neg (by simpa [Bool.and_eq_true] using hcond), zero_add]
      congr 1
      ext v; simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hd, hf⟩; exact ⟨Nat.lt_succ_of_lt hlt, hd, hf⟩
      · rintro ⟨hv, hd, hf⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | heq
        · exact ⟨hlt, hd, hf⟩
        · exact absurd ⟨heq ▸ hd, heq ▸ hf⟩ hok

/- ### CubicGirth5 and CTGood Soundness -/

structure CubicGirth5 (n : ℕ) (G : Fin n → Fin n → Prop) [DecidableRel G] : Prop where
  symm : ∀ a b, G a b → G b a
  loopless : ∀ a, ¬ G a a
  deg3 : ∀ a, (Finset.univ.filter (fun b => G a b)).card = 3
  noTri : ∀ a b c, G a b → G b c → G c a → False
  noC4 : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    G a b → G b c → G c d → G d a → False

structure CTGood (n : ℕ) (adj deg forb : ℕ) (G : Fin n → Fin n → Prop) : Prop where
  adj_sub : ∀ i j : Fin n, bit (row adj i.1) j.1 = true → G i j
  adj_symm : ∀ i j : Fin n, bit (row adj i.1) j.1 = bit (row adj j.1) i.1
  forb_disj : ∀ i j : Fin n, bit (row forb i.1) j.1 = true → ¬ G i j
  forb_symm : ∀ i j : Fin n, bit (row forb i.1) j.1 = bit (row forb j.1) i.1
  deg_eq : ∀ i : Fin n, degOf deg i.1 = (Finset.univ.filter (fun j : Fin n => bit (row adj i.1) j.1 = true)).card


def NoFiveCycle (n : ℕ) (G : Fin n → Fin n → Prop) : Prop :=
  ∀ a b c d e : Fin n,
    a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
    G a b → G b c → G c d → G d e → G e a → False

lemma ctGood_addEdge {n adj deg forb : ℕ} {G : Fin n → Fin n → Prop}
    (hn : n ≤ 16) (hg : CTGood n adj deg forb G)
    {u v : ℕ} (hu : u < n) (hv : v < n) (huv : u ≠ v)
    (hdu : degOf deg u < 3) (hdv : degOf deg v < 3)
    (hnot : bit (row adj u) v = false) (hGuv : G ⟨u, hu⟩ ⟨v, hv⟩) (hGvu : G ⟨v, hv⟩ ⟨u, hu⟩) :
    CTGood n (addE adj u v) (addD deg u v) forb G where
  adj_sub := fun i j hij => by
    rw [bit_row_addE adj u v i.1 j.1 (by omega) (by omega) (by omega),
        Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at hij
    rcases hij with (h0 | ⟨hi, hj⟩) | ⟨hi, hj⟩
    · exact hg.adj_sub i j h0
    · have : i = ⟨u, hu⟩ := Fin.ext hi
      have : j = ⟨v, hv⟩ := Fin.ext hj
      subst ‹i = _› ‹j = _›; exact hGuv
    · have : i = ⟨v, hv⟩ := Fin.ext hi
      have : j = ⟨u, hu⟩ := Fin.ext hj
      subst ‹i = _› ‹j = _›; exact hGvu
  adj_symm := fun i j => by
    rw [bit_row_addE adj u v i.1 j.1 (by omega) (by omega) (by omega),
        bit_row_addE adj u v j.1 i.1 (by omega) (by omega) (by omega), hg.adj_symm i j]
    cases bit (row adj j.1) i.1 <;> cases decide (i.1 = u) <;> cases decide (j.1 = v) <;>
      cases decide (i.1 = v) <;> cases decide (j.1 = u) <;> rfl
  forb_disj := hg.forb_disj
  forb_symm := hg.forb_symm
  deg_eq := fun i => by
    rw [degOf_addD deg u v i.1 hdu hdv huv, hg.deg_eq i]
    by_cases hiu : i.1 = u
    · simp only [hiu, huv, ↓reduceIte, add_zero]
      have hfilt : Finset.univ.filter (fun j : Fin n => bit (row (addE adj u v) u) j.1 = true) =
          insert ⟨v, hv⟩ (Finset.univ.filter (fun j : Fin n => bit (row adj u) j.1 = true)) := by
        ext j
        rw [mem_filter, mem_insert, mem_filter, bit_row_addE adj u v u j.1 (by omega) (by omega) (by omega)]
        simp only [mem_univ, true_and, Fin.ext_iff, decide_true, decide_eq_false huv,
          Bool.true_and, Bool.false_and, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
        tauto
      rw [hfilt, card_insert_of_notMem (by simp [hnot])]
    · by_cases hiv : i.1 = v
      · simp only [hiv, huv.symm, ↓reduceIte, add_zero]
        have hnot' : bit (row adj v) u = false := by
          have hs := hg.adj_symm ⟨u, hu⟩ ⟨v, hv⟩; simpa [hnot] using hs.symm
        have hfilt : Finset.univ.filter (fun j : Fin n => bit (row (addE adj u v) v) j.1 = true) =
            insert ⟨u, hu⟩ (Finset.univ.filter (fun j : Fin n => bit (row adj v) j.1 = true)) := by
          ext j
          rw [mem_filter, mem_insert, mem_filter, bit_row_addE adj u v v j.1 (by omega) (by omega) (by omega)]
          simp only [mem_univ, true_and, Fin.ext_iff, decide_true, decide_eq_false huv.symm,
            Bool.true_and, Bool.false_and, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
          tauto
        rw [hfilt, card_insert_of_notMem (by simp [hnot'])]
      · simp only [hiu, hiv, ↓reduceIte, add_zero]
        congr 1; ext j
        rw [mem_filter, mem_filter, bit_row_addE adj u v i.1 j.1 (by omega) (by omega) (by omega)]
        simp only [mem_univ, true_and, decide_eq_false hiu, decide_eq_false hiv,
          Bool.false_and, Bool.or_false]

lemma ctGood_addForb {n adj deg forb : ℕ} {G : Fin n → Fin n → Prop}
    (hn : n ≤ 16) (hg : CTGood n adj deg forb G)
    {u v : ℕ} (hu : u < n) (hv : v < n)
    (hnotG : ¬ G ⟨u, hu⟩ ⟨v, hv⟩) (hnotG' : ¬ G ⟨v, hv⟩ ⟨u, hu⟩) :
    CTGood n adj deg (addE forb u v) G where
  adj_sub := hg.adj_sub
  adj_symm := hg.adj_symm
  forb_disj := fun i j hij => by
    rw [bit_row_addE forb u v i.1 j.1 (by omega) (by omega) (by omega),
        Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at hij
    rcases hij with (h0 | ⟨hi, hj⟩) | ⟨hi, hj⟩
    · exact hg.forb_disj i j h0
    · have : i = ⟨u, hu⟩ := Fin.ext hi
      have : j = ⟨v, hv⟩ := Fin.ext hj
      subst ‹i = _› ‹j = _›; exact hnotG
    · have : i = ⟨v, hv⟩ := Fin.ext hi
      have : j = ⟨u, hu⟩ := Fin.ext hj
      subst ‹i = _› ‹j = _›; exact hnotG'
  forb_symm := fun i j => by
    rw [bit_row_addE forb u v i.1 j.1 (by omega) (by omega) (by omega),
        bit_row_addE forb u v j.1 i.1 (by omega) (by omega) (by omega), hg.forb_symm i j]
    cases bit (row forb j.1) i.1 <;> cases decide (i.1 = u) <;> cases decide (j.1 = v) <;>
      cases decide (i.1 = v) <;> cases decide (j.1 = u) <;> rfl
  deg_eq := hg.deg_eq

lemma ctGood_addForbs {n adj deg : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G]
    (hn : n ≤ 16) (hG : CubicGirth5 n G) {u : ℕ} (hu : u < n) :
    ∀ (vs : List ℕ) (forb : ℕ), CTGood n adj deg forb G →
      (∀ v ∈ vs, ∃ hv : v < n, ¬ G ⟨u, hu⟩ ⟨v, hv⟩) →
      CTGood n adj deg (addForbs forb u vs) G := by
  intro vs
  induction vs with
  | nil => intro forb hg _; exact hg
  | cons v rest ih =>
    intro forb hg hall
    obtain ⟨hv, hnot⟩ := hall v (List.mem_cons_self ..)
    have hg1 := ctGood_addForb hn hg hu hv hnot (fun h => hnot (hG.symm _ _ h))
    exact ih (addE forb u v) hg1 (fun w hw => hall w (List.mem_cons_of_mem _ hw))

/-- Generalized swap symmetry: any two vertices with identical `row adj` and `row forb` can be swapped! -/
lemma ctGood_swap_gen {n adj deg forb : ℕ} {G : Fin n → Fin n → Prop}
    (hg : CTGood n adj deg forb G) {a b : Fin n}
    (hrowA : row adj a.1 = row adj b.1) (hrowF : row forb a.1 = row forb b.1) :
    CTGood n adj deg forb (fun i j => G (Equiv.swap a b i) (Equiv.swap a b j)) := by
  let τ := Equiv.swap a b
  have hpres : ∀ (M : ℕ), (∀ i j : Fin n, bit (row M i.1) j.1 = bit (row M j.1) i.1) →
      row M a.1 = row M b.1 →
      ∀ i j : Fin n, bit (row M (τ i).1) (τ j).1 = bit (row M i.1) j.1 := by
    intro M hsymm hrow
    have step1 : ∀ x y : Fin n, bit (row M (τ x).1) y.1 = bit (row M x.1) y.1 := by
      intro x y
      by_cases hxa : x = a
      · subst hxa; simp only [τ, Equiv.swap_apply_left]; rw [hrow]
      · by_cases hxb : x = b
        · subst hxb; simp only [τ, Equiv.swap_apply_right]; rw [hrow]
        · simp only [τ, Equiv.swap_apply_of_ne_of_ne hxa hxb]
    intro i j
    calc bit (row M (τ i).1) (τ j).1
        = bit (row M (τ j).1) (τ i).1 := hsymm (τ i) (τ j)
      _ = bit (row M j.1) (τ i).1     := step1 j (τ i)
      _ = bit (row M (τ i).1) j.1     := hsymm j (τ i)
      _ = bit (row M i.1) j.1         := step1 i j
  refine ⟨?_, hg.adj_symm, ?_, hg.forb_symm, hg.deg_eq⟩
  · intro i j hij
    have h1 := hpres adj hg.adj_symm hrowA i j
    rw [hij] at h1
    exact hg.adj_sub (τ i) (τ j) h1
  · intro i j hij
    have h1 := hpres forb hg.forb_symm hrowF i j
    rw [hij] at h1
    exact hg.forb_disj (τ i) (τ j) h1

lemma missing_mem_valid {no5 : Bool} {n adj deg forb : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G]
    (hG : CubicGirth5 n G) (hno5 : no5 = true → NoFiveCycle n G)
    (hg : CTGood n adj deg forb G)
    {u v : Fin n} (hGuv : G u v) (hnot : bit (row adj u.1) v.1 = false) :
    degOf deg v.1 < 3 ∧ bit (forbidOf no5 n adj forb u.1) v.1 = false := by
  constructor
  · rw [hg.deg_eq v]
    have hsub : Finset.univ.filter (fun k : Fin n => bit (row adj v.1) k.1 = true) ⊂
        Finset.univ.filter (fun k : Fin n => G v k) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun k hk => mem_filter.mpr ⟨mem_univ _, hg.adj_sub v k (mem_filter.mp hk).2⟩, fun heq => ?_⟩
      have hu_in : u ∈ Finset.univ.filter (fun k : Fin n => bit (row adj v.1) k.1 = true) := by
        rw [heq]; exact mem_filter.mpr ⟨mem_univ _, hG.symm u v hGuv⟩
      have h1 : bit (row adj v.1) u.1 = true := (mem_filter.mp hu_in).2
      rw [hg.adj_symm v u, hnot] at h1; cases h1
    have hlt := Finset.card_lt_card hsub
    rw [hG.deg3 v] at hlt; exact hlt
  · have hbase : bit (row adj u.1 ||| orNbrs adj (row adj u.1) n 0 |||
        orNbrs adj (orNbrs adj (row adj u.1) n 0) n 0 ||| row forb u.1 ||| (1 <<< u.1)) v.1 = false := by
      by_contra h
      have ht : bit (row adj u.1 ||| orNbrs adj (row adj u.1) n 0 |||
          orNbrs adj (orNbrs adj (row adj u.1) n 0) n 0 ||| row forb u.1 ||| (1 <<< u.1)) v.1 = true := by
        cases h0 : bit _ v.1 <;> simp_all
      simp only [bit_or, Bool.or_eq_true] at ht
      rcases ht with (((h1 | h2) | h3) | h4) | h5
      · rw [hnot] at h1; cases h1
      · rw [orNbrs_bit] at h2
        rcases h2 with h0 | ⟨k, hkn, hk1, hkv⟩
        · rw [bit_zero] at h0; cases h0
        · exact hG.noTri u ⟨k, hkn⟩ v (hg.adj_sub u ⟨k, hkn⟩ hk1) (hg.adj_sub ⟨k, hkn⟩ v hkv) (hG.symm u v hGuv)
      · rw [orNbrs_bit] at h3
        rcases h3 with h0 | ⟨k2, hk2n, hk2m2, hk2v⟩
        · rw [bit_zero] at h0; cases h0
        · rw [orNbrs_bit] at hk2m2
          rcases hk2m2 with h0 | ⟨k1, hk1n, hk1m1, hk1k2⟩
          · rw [bit_zero] at h0; cases h0
          · let a : Fin n := u; let b : Fin n := ⟨k1, hk1n⟩; let c : Fin n := ⟨k2, hk2n⟩; let d : Fin n := v
            have hab_e : G a b := hg.adj_sub a b hk1m1
            have hbc_e : G b c := hg.adj_sub b c hk1k2
            have hcd_e : G c d := hg.adj_sub c d hk2v
            have hda_e : G d a := hG.symm a d hGuv
            have hab : a ≠ b := fun h => hG.loopless a (h ▸ hab_e)
            have hbc : b ≠ c := fun h => hG.loopless b (h ▸ hbc_e)
            have hcd : c ≠ d := fun h => hG.loopless c (h ▸ hcd_e)
            have had : a ≠ d := fun h => hG.loopless a (h ▸ hda_e)
            have hac : a ≠ c := fun h => by
              have h' : u.1 = k2 := congrArg Fin.val h
              rw [← h', hnot] at hk2v; cases hk2v
            have hbd : b ≠ d := fun h => by
              have h' : k1 = v.1 := congrArg Fin.val h
              rw [h', hnot] at hk1m1; cases hk1m1
            exact hG.noC4 a b c d hab hac had hbc hbd hcd hab_e hbc_e hcd_e hda_e
      · exact hg.forb_disj u v h4 hGuv
      · rw [bit_eq_testBit, testBit_one_shiftLeft, decide_eq_true_eq] at h5
        exact hG.loopless u (Fin.ext h5 ▸ hGuv)
    unfold forbidOf
    cases hno5_val : no5
    · simpa using hbase
    · simp only [↓reduceIte, bit_or, hbase, Bool.false_or]
      by_contra h
      have h4 : bit (orNbrs adj (orNbrs adj (orNbrs adj (row adj u.1) n 0) n 0) n 0) v.1 = true := by
        cases h0 : bit _ v.1 <;> simp_all
      rw [orNbrs_bit] at h4
      rcases h4 with h0 | ⟨k3, hk3n, hk3m3, hk3v⟩
      · rw [bit_zero] at h0; cases h0
      · rw [orNbrs_bit] at hk3m3
        rcases hk3m3 with h0 | ⟨k2, hk2n, hk2m2, hk2k3⟩
        · rw [bit_zero] at h0; cases h0
        · rw [orNbrs_bit] at hk2m2
          rcases hk2m2 with h0 | ⟨k1, hk1n, hk1m1, hk1k2⟩
          · rw [bit_zero] at h0; cases h0
          · let a : Fin n := u; let b : Fin n := ⟨k1, hk1n⟩; let c : Fin n := ⟨k2, hk2n⟩
            let d : Fin n := ⟨k3, hk3n⟩; let e : Fin n := v
            have hab_e : G a b := hg.adj_sub a b hk1m1
            have hbc_e : G b c := hg.adj_sub b c hk1k2
            have hcd_e : G c d := hg.adj_sub c d hk2k3
            have hde_e : G d e := hg.adj_sub d e hk3v
            have hea_e : G e a := hG.symm a e hGuv
            have hab : a ≠ b := fun h => hG.loopless a (h ▸ hab_e)
            have hbc : b ≠ c := fun h => hG.loopless b (h ▸ hbc_e)
            have hcd : c ≠ d := fun h => hG.loopless c (h ▸ hcd_e)
            have hde : d ≠ e := fun h => hG.loopless d (h ▸ hde_e)
            have hae : a ≠ e := fun h => hG.loopless a (h ▸ hea_e)
            have hac : a ≠ c := fun h => hG.noTri a d e (h ▸ hcd_e) hde_e hea_e
            have had : a ≠ d := fun h => by
              have h' : u.1 = k3 := congrArg Fin.val h
              rw [← h', hnot] at hk3v; cases hk3v
            have hbd : b ≠ d := fun h => hG.noTri a b e hab_e (h ▸ hde_e) hea_e
            have hbe : b ≠ e := fun h => by
              have h' : k1 = v.1 := congrArg Fin.val h
              rw [h', hnot] at hk1m1; cases hk1m1
            have hce : c ≠ e := fun h => hG.noTri a b c hab_e hbc_e (h ▸ hea_e)
            exact hno5 hno5_val a b c d e hab hac had hae hbc hbd hbe hcd hce hde
              hab_e hbc_e hcd_e hde_e hea_e
lemma card_missing_eq {n adj deg forb : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G]
    (hG : CubicGirth5 n G) (hg : CTGood n adj deg forb G) (u : Fin n) :
    (Finset.univ.filter (fun v : Fin n => G u v ∧ bit (row adj u.1) v.1 = false)).card =
      3 - degOf deg u.1 := by
  have hsub : Finset.univ.filter (fun v : Fin n => bit (row adj u.1) v.1 = true) ⊆
      Finset.univ.filter (fun v : Fin n => G u v) :=
    fun v hv => mem_filter.mpr ⟨mem_univ _, hg.adj_sub u v (mem_filter.mp hv).2⟩
  have hsdiff : Finset.univ.filter (fun v : Fin n => G u v ∧ bit (row adj u.1) v.1 = false) =
      Finset.univ.filter (fun v : Fin n => G u v) \
      Finset.univ.filter (fun v : Fin n => bit (row adj u.1) v.1 = true) := by
    ext v; simp only [mem_filter, mem_univ, true_and, mem_sdiff, Bool.eq_false_iff]
  have hadd := Finset.card_sdiff_add_card_eq_card hsub
  rw [← hsdiff, hG.deg3 u, ← hg.deg_eq u] at hadd
  omega

lemma checkLeafGo_sound {n adj c0 c1 : ℕ} {G : Fin n → Fin n → Prop}
    (hadj : ∀ i j : Fin n, bit (row adj i.1) j.1 = true ↔ G i j) :
    ∀ k ≤ n, checkLeafGo n adj c0 c1 k = true →
      ∀ u : Fin n, u.1 < k →
        let v0 := partner c0 u.1
        let v1 := partner c1 u.1
        ∃ (h0 : v0 < n) (h1 : v1 < n),
          v0 ≠ v1 ∧ partner c0 v0 = u.1 ∧ partner c1 v1 = u.1 ∧
          G u ⟨v0, h0⟩ ∧ G u ⟨v1, h1⟩ := by
  intro k
  induction k with
  | zero => intro _ _ u hu; omega
  | succ k ih =>
    intro hk hchk u hu
    unfold checkLeafGo at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h01⟩, hp0⟩, hp1⟩, ha0⟩, ha1⟩, hrest⟩ := hchk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq
    · exact ih (by omega) hrest u hlt
    · have hu_eq : u = ⟨k, hk⟩ := Fin.ext heq
      subst hu_eq
      exact ⟨h0, h1, h01, hp0, hp1,
        (hadj ⟨k, hk⟩ ⟨partner c0 k, h0⟩).mp ha0,
        (hadj ⟨k, hk⟩ ⟨partner c1 k, h1⟩).mp ha1⟩

lemma coloring_of_checkLeaf {n adj c0 c1 : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G]
    (hG : CubicGirth5 n G)
    (hadj : ∀ i j : Fin n, bit (row adj i.1) j.1 = true ↔ G i j)
    (hchk : checkLeafGo n adj c0 c1 n = true) :
    ∃ col : Sym2 (Fin n) → Fin 3, ∀ u : Fin n, ∀ c : Fin 3, ∃ v : Fin n, G u v ∧ col s(u, v) = c := by
  have hall := checkLeafGo_sound hadj n le_rfl hchk
  have hsym0 : ∀ a b : Fin n, partner c0 a.1 = b.1 ↔ partner c0 b.1 = a.1 := fun a b => by
    constructor <;> intro h
    · obtain ⟨_, _, _, hp0, _, _, _⟩ := hall a a.2; rw [h] at hp0; exact hp0
    · obtain ⟨_, _, _, hp0, _, _, _⟩ := hall b b.2; rw [h] at hp0; exact hp0
  have hsym1 : ∀ a b : Fin n, partner c1 a.1 = b.1 ↔ partner c1 b.1 = a.1 := fun a b => by
    constructor <;> intro h
    · obtain ⟨_, _, _, _, hp1, _, _⟩ := hall a a.2; rw [h] at hp1; exact hp1
    · obtain ⟨_, _, _, _, hp1, _, _⟩ := hall b b.2; rw [h] at hp1; exact hp1
  let f : Fin n → Fin n → Fin 3 := fun a b =>
    if partner c0 a.1 = b.1 then 0 else if partner c1 a.1 = b.1 then 1 else 2
  have hfsym : ∀ a b : Fin n, f a b = f b a := fun a b => by
    dsimp only [f]
    by_cases h0 : partner c0 a.1 = b.1
    · rw [if_pos h0, if_pos ((hsym0 a b).mp h0)]
    · rw [if_neg h0, if_neg (fun h => h0 ((hsym0 a b).mpr h))]
      by_cases h1 : partner c1 a.1 = b.1
      · rw [if_pos h1, if_pos ((hsym1 a b).mp h1)]
      · rw [if_neg h1, if_neg (fun h => h1 ((hsym1 a b).mpr h))]
  let col : Sym2 (Fin n) → Fin 3 := Sym2.lift ⟨f, hfsym⟩
  refine ⟨col, fun u c => ?_⟩
  obtain ⟨h0, h1, h01, _, _, hG0, hG1⟩ := hall u u.2
  let v0 : Fin n := ⟨partner c0 u.1, h0⟩
  let v1 : Fin n := ⟨partner c1 u.1, h1⟩
  have hv01 : v0 ≠ v1 := fun h => h01 (congrArg Fin.val h)
  fin_cases c
  · exact ⟨v0, hG0, by change f u v0 = 0; simp [f, v0]⟩
  · exact ⟨v1, hG1, by change f u v1 = 1; simp [f, v1, h01]⟩
  · have hsub : ({v0, v1} : Finset (Fin n)) ⊂ Finset.univ.filter (fun v : Fin n => G u v) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun w hw => ?_, fun h => ?_⟩
      · simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, hG0⟩
        · exact mem_filter.mpr ⟨mem_univ _, hG1⟩
      · have hcard2 : ({v0, v1} : Finset (Fin n)).card = 2 := Finset.card_pair hv01
        have hcard3 : (Finset.univ.filter (fun v : Fin n => G u v)).card = 3 := hG.deg3 u
        rw [← h, hcard2] at hcard3; omega
    obtain ⟨v2, hv2G, hv2n⟩ := Finset.exists_of_ssubset hsub
    simp only [mem_filter, mem_univ, true_and] at hv2G
    simp only [mem_insert, mem_singleton, not_or] at hv2n
    have hne0 : partner c0 u.1 ≠ v2.1 := fun h => hv2n.1 (Fin.ext h.symm)
    have hne1 : partner c1 u.1 ≠ v2.1 := fun h => hv2n.2 (Fin.ext h.symm)
    exact ⟨v2, hv2G, by change f u v2 = 2; simp [f, hne0, hne1]⟩

lemma full_adj_of_fullDeg {n adj deg forb : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G]
    (hG : CubicGirth5 n G) (hg : CTGood n adj deg forb G)
    (hdeg : deg = (1 <<< (2 * n)) - 1) :
    ∀ i j : Fin n, bit (row adj i.1) j.1 = true ↔ G i j := by
  intro i j
  refine ⟨hg.adj_sub i j, fun hij => ?_⟩
  have hsub : Finset.univ.filter (fun k : Fin n => bit (row adj i.1) k.1 = true) ⊆
      Finset.univ.filter (fun k : Fin n => G i k) :=
    fun k hk => mem_filter.mpr ⟨mem_univ _, hg.adj_sub i k (mem_filter.mp hk).2⟩
  have hc : (Finset.univ.filter (fun k : Fin n => bit (row adj i.1) k.1 = true)).card = 3 := by
    rw [← hg.deg_eq i, hdeg, degOf_fullDeg n i.1 i.2]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc, hG.deg3 i])
  have hm : j ∈ Finset.univ.filter (fun k : Fin n => G i k) := mem_filter.mpr ⟨mem_univ _, hij⟩
  rw [← heq, mem_filter] at hm
  exact hm.2

lemma card_le_countValid {n deg fmask : ℕ} (S : Finset (Fin n))
    (hS : ∀ v ∈ S, degOf deg v.1 < 3 ∧ bit fmask v.1 = false) :
    S.card ≤ countValid deg fmask n := by
  rw [countValid_eq_card n deg fmask n le_rfl]
  exact Finset.card_le_card (fun v hv => mem_filter.mpr ⟨mem_univ _, v.2, hS v hv⟩)


lemma allEqRow_mem {n adj forb u v1 : ℕ} : ∀ (vs : List ℕ),
    allEqRow n adj forb u v1 vs = true →
    ∀ v ∈ vs, v < n ∧ u ≠ v ∧ row adj v = row adj v1 ∧ row forb v = row forb v1 := by
  intro vs
  induction vs with
  | nil => intro _ v hv; cases hv
  | cons w rest ih =>
    intro h v hv
    unfold allEqRow at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at h
    rcases List.mem_cons.mp hv with rfl | hmem
    · exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
    · exact ih h.2 v hmem

theorem checkTree_sound (isPet no5 : Bool) (n : ℕ) (hn : n ≤ 16) :
    ∀ (t : CTree) (adj deg forb : ℕ),
      checkTree isPet no5 n adj deg forb t = true →
      ∀ (G : Fin n → Fin n → Prop) [DecidableRel G],
        CubicGirth5 n G →
        (no5 = true → NoFiveCycle n G) →
        CTGood n adj deg forb G →
        if isPet then
          ∃ σ : Fin n ≃ Fin n, ∀ i j : Fin n, bit (row petTarget i.1) j.1 = true ↔ G (σ i) (σ j)
        else
          ∃ col : Sym2 (Fin n) → Fin 3, ∀ u : Fin n, ∀ c : Fin 3, ∃ v : Fin n, G u v ∧ col s(u, v) = c := by
  intro t
  induction t with
  | P =>
    intro adj deg forb hchk G _ hG _ hg
    unfold checkTree at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨hisPet, hadj⟩, hdeg⟩ := hchk
    subst hisPet
    simp only [↓reduceIte]
    have hfull := full_adj_of_fullDeg hG hg hdeg
    rw [hadj] at hfull
    exact ⟨Equiv.refl (Fin n), hfull⟩
  | L c0 c1 =>
    intro adj deg forb hchk G _ hG _ hg
    unfold checkTree at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
    obtain ⟨⟨hisPet, hdeg⟩, hleaf⟩ := hchk
    subst hisPet
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact coloring_of_checkLeaf hG (full_adj_of_fullDeg hG hg hdeg) hleaf
  | D u =>
    intro adj deg forb hchk G _ hG hno5 hg
    unfold checkTree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hu, _⟩, hlt⟩ := hchk
    let u' : Fin n := ⟨u, hu⟩
    have hle : (Finset.univ.filter (fun v : Fin n => G u' v ∧ bit (row adj u'.1) v.1 = false)).card ≤
        countValid deg (forbidOf no5 n adj forb u'.1) n :=
      card_le_countValid _ (fun v hv => by
        simp only [mem_filter, mem_univ, true_and] at hv
        exact missing_mem_valid hG hno5 hg hv.1 hv.2)
    rw [card_missing_eq hG hg u'] at hle
    change 3 - degOf deg u ≤ countValid deg (forbidOf no5 n adj forb u) n at hle
    omega
  | F u v t ih =>
    intro adj deg forb hchk G _ hG hno5 hg
    unfold checkTree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨hu, hv⟩, huv⟩, hdu⟩, hdv⟩, hnot⟩, hlt⟩, hrec⟩ := hchk
    let u' : Fin n := ⟨u, hu⟩
    let v' : Fin n := ⟨v, hv⟩
    have hGuv : G u' v' := by
      by_contra hno
      have hle : (Finset.univ.filter (fun w : Fin n => G u' w ∧ bit (row adj u'.1) w.1 = false)).card ≤
          countValid deg (forbidOf no5 n adj forb u'.1 ||| (1 <<< v)) n :=
        card_le_countValid _ (fun w hw => by
          simp only [mem_filter, mem_univ, true_and] at hw
          obtain ⟨hdw, hfm⟩ := missing_mem_valid hG hno5 hg hw.1 hw.2
          have hwv : v ≠ w.1 := fun h => hno ((Fin.ext h.symm : w = v') ▸ hw.1)
          refine ⟨hdw, ?_⟩
          rw [bit_or, hfm, Bool.false_or, bit_eq_testBit, testBit_one_shiftLeft, decide_eq_false hwv])
      rw [card_missing_eq hG hg u'] at hle
      change 3 - degOf deg u ≤ countValid deg (forbidOf no5 n adj forb u ||| (1 <<< v)) n at hle
      omega
    exact ih _ _ _ hrec G hG hno5 (ctGood_addEdge hn hg hu hv huv hdu hdv hnot hGuv (hG.symm _ _ hGuv))
  | S u v tYes tNo ihYes ihNo =>
    intro adj deg forb hchk G _ hG hno5 hg
    unfold checkTree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨hu, hv⟩, huv⟩, hdu⟩, hdv⟩, hnot⟩, hYes⟩, hNo⟩ := hchk
    by_cases hGuv : G ⟨u, hu⟩ ⟨v, hv⟩
    · exact ihYes _ _ _ hYes G hG hno5 (ctGood_addEdge hn hg hu hv huv hdu hdv hnot hGuv (hG.symm _ _ hGuv))
    · exact ihNo _ _ _ hNo G hG hno5 (ctGood_addForb hn hg hu hv hGuv (fun h => hGuv (hG.symm _ _ h)))
  | Y u v1 vs tYes tNo ihYes ihNo =>
    intro adj deg forb hchk G _ hG hno5 hg
    unfold checkTree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hun, hv1n⟩, huv1⟩, hdu⟩, hdv1⟩, hnotv1⟩, heqrow⟩, hYes⟩, hNo⟩ := hchk
    by_cases h1 : G ⟨u, hun⟩ ⟨v1, hv1n⟩
    · exact ihYes _ _ _ hYes G hG hno5
        (ctGood_addEdge hn hg hun hv1n huv1 hdu hdv1 hnotv1 h1 (hG.symm _ _ h1))
    · by_cases h2 : ∃ v ∈ vs, ∃ hv : v < n, G ⟨u, hun⟩ ⟨v, hv⟩
      · obtain ⟨v, hvmem, hvn, hGuv⟩ := h2
        obtain ⟨_, huv, hrowA, hrowF⟩ := allEqRow_mem vs heqrow v hvmem
        let τ : Fin n ≃ Fin n := Equiv.swap ⟨v1, hv1n⟩ ⟨v, hvn⟩
        let G' : Fin n → Fin n → Prop := fun i j => G (τ i) (τ j)
        have hG' : CubicGirth5 n G' := by
          refine ⟨fun a b h => hG.symm _ _ h, fun a h => hG.loopless _ h, fun a => ?_,
            fun a b c h1 h2 h3 => hG.noTri _ _ _ h1 h2 h3,
            fun a b c d hab hac had hbc hbd hcd h1 h2 h3 h4 =>
              hG.noC4 _ _ _ _ (τ.injective.ne hab) (τ.injective.ne hac) (τ.injective.ne had)
                (τ.injective.ne hbc) (τ.injective.ne hbd) (τ.injective.ne hcd) h1 h2 h3 h4⟩
          have hcard_eq : (Finset.univ.filter (fun b : Fin n => G (τ a) (τ b))).card =
              (Finset.univ.filter (fun b : Fin n => G (τ a) b)).card := by
            apply Finset.card_bij (fun b _ => τ b)
            · intro b hb; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩
            · intro a1 _ a2 _ h; exact τ.injective h
            · intro b hb; exact ⟨τ.symm b, mem_filter.mpr ⟨mem_univ _, by simpa [G'] using (mem_filter.mp hb).2⟩, τ.apply_symm_apply b⟩
          exact hcard_eq.trans (hG.deg3 (τ a))
        have hno5' : no5 = true → NoFiveCycle n G' := fun hn5 a b c d e
            hab hac had hae hbc hbd hbe hcd hce hde e1 e2 e3 e4 e5 =>
          hno5 hn5 (τ a) (τ b) (τ c) (τ d) (τ e)
            (τ.injective.ne hab) (τ.injective.ne hac) (τ.injective.ne had) (τ.injective.ne hae)
            (τ.injective.ne hbc) (τ.injective.ne hbd) (τ.injective.ne hbe)
            (τ.injective.ne hcd) (τ.injective.ne hce) (τ.injective.ne hde) e1 e2 e3 e4 e5
        have hg' : CTGood n adj deg forb G' :=
          ctGood_swap_gen hg hrowA.symm hrowF.symm
        have hτu : τ ⟨u, hun⟩ = ⟨u, hun⟩ :=
          Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne huv1) (Fin.ne_of_val_ne huv)
        have hτv1 : τ ⟨v1, hv1n⟩ = ⟨v, hvn⟩ := Equiv.swap_apply_left _ _
        have hG'uv1 : G' ⟨u, hun⟩ ⟨v1, hv1n⟩ := by dsimp only [G']; rw [hτu, hτv1]; exact hGuv
        have hres := ihYes _ _ _ hYes G' hG' hno5'
          (ctGood_addEdge hn hg' hun hv1n huv1 hdu hdv1 hnotv1 hG'uv1 (hG'.symm _ _ hG'uv1))
        cases isPet
        · simp only [Bool.false_eq_true, ↓reduceIte] at hres ⊢
          obtain ⟨col', hcol'⟩ := hres
          refine ⟨fun s => col' (Sym2.map τ.symm s), fun w c => ?_⟩
          obtain ⟨z, hz, hcz⟩ := hcol' (τ.symm w) c
          refine ⟨τ z, ?_, ?_⟩
          · dsimp only [G'] at hz; rwa [τ.apply_symm_apply] at hz
          · dsimp only; rw [Sym2.map_mk, τ.symm_apply_apply]; exact hcz
        · simp only [↓reduceIte] at hres ⊢
          obtain ⟨σ, hσ⟩ := hres
          exact ⟨σ.trans τ, fun i j => hσ i j⟩
      · have hnotvs : ∀ v ∈ vs, ∃ hv : v < n, ¬ G ⟨u, hun⟩ ⟨v, hv⟩ := fun v hvmem => by
          obtain ⟨hvn, _, _, _⟩ := allEqRow_mem vs heqrow v hvmem
          exact ⟨hvn, fun h => h2 ⟨v, hvmem, hvn, h⟩⟩
        have hg1 := ctGood_addForb hn hg hun hv1n h1 (fun h => h1 (hG.symm _ _ h))
        have hg2 := ctGood_addForbs hn hG hun vs (addE forb u v1) hg1 hnotvs
        exact ihNo _ _ _ hNo G hG hno5 hg2

def checkInitEdges (n : ℕ) (adj deg : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (u, v) :: rest =>
    decide (u < n && v < n && u != v) &&
    degOf deg u < 3 && degOf deg v < 3 &&
    !(bit (row adj u) v) &&
    checkInitEdges n (addE adj u v) (addD deg u v) rest

lemma ctGood_zero {n : ℕ} {G : Fin n → Fin n → Prop} : CTGood n 0 0 0 G where
  adj_sub := fun _ _ h => by rw [row_zero, bit_zero] at h; cases h
  adj_symm := fun _ _ => by simp [row_zero, bit_zero]
  forb_disj := fun _ _ h => by rw [row_zero, bit_zero] at h; cases h
  forb_symm := fun _ _ => by simp [row_zero, bit_zero]
  deg_eq := fun i => by simp [degOf, row_zero, bit_zero]

lemma ctGood_foldl_edges {n : ℕ} (hn : n ≤ 16) {G : Fin n → Fin n → Prop} [DecidableRel G]
    (hG : CubicGirth5 n G) :
    ∀ (es : List (ℕ × ℕ)) (adj deg : ℕ),
      CTGood n adj deg 0 G →
      checkInitEdges n adj deg es = true →
      (∀ p ∈ es, ∃ (h1 : p.1 < n) (h2 : p.2 < n), G ⟨p.1, h1⟩ ⟨p.2, h2⟩) →
      CTGood n (es.foldl (fun a p => addE a p.1 p.2) adj)
               (es.foldl (fun d p => addD d p.1 p.2) deg) 0 G := by
  intro es
  induction es with
  | nil => intro adj deg hg _ _; exact hg
  | cons p rest ih =>
    intro adj deg hg hchk hall
    rcases p with ⟨u, v⟩
    unfold checkInitEdges at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨⟨⟨hu, hv⟩, huv⟩, hdu⟩, hdv⟩, hnot⟩, hrest⟩ := hchk
    obtain ⟨_, _, hGuv⟩ := hall (u, v) (List.mem_cons_self ..)
    exact ih (addE adj u v) (addD deg u v)
      (ctGood_addEdge hn hg hu hv huv hdu hdv hnot hGuv (hG.symm _ _ hGuv))
      hrest (fun q hq => hall q (List.mem_cons_of_mem _ hq))

lemma ctGood_foldl_forbs {n : ℕ} (hn : n ≤ 16) {G : Fin n → Fin n → Prop} [DecidableRel G]
    (hG : CubicGirth5 n G) (adj deg : ℕ) :
    ∀ (fs : List (ℕ × ℕ)) (forb : ℕ),
      CTGood n adj deg forb G →
      (∀ p ∈ fs, ∃ (h1 : p.1 < n) (h2 : p.2 < n), ¬ G ⟨p.1, h1⟩ ⟨p.2, h2⟩) →
      CTGood n adj deg (fs.foldl (fun a p => addE a p.1 p.2) forb) G := by
  intro fs
  induction fs with
  | nil => intro forb hg _; exact hg
  | cons p rest ih =>
    intro forb hg hall
    rcases p with ⟨u, v⟩
    obtain ⟨hu, hv, hnot⟩ := hall (u, v) (List.mem_cons_self ..)
    exact ih (addE forb u v)
      (ctGood_addForb hn hg hu hv hnot (fun h => hnot (hG.symm _ _ h)))
      (fun q hq => hall q (List.mem_cons_of_mem _ hq))

lemma ctGood_edges_forbs {n : ℕ} (hn : n ≤ 16) {G : Fin n → Fin n → Prop} [DecidableRel G]
    (hG : CubicGirth5 n G) (es fs : List (ℕ × ℕ))
    (hchk : checkInitEdges n 0 0 es = true)
    (he : ∀ p ∈ es, ∃ (h1 : p.1 < n) (h2 : p.2 < n), G ⟨p.1, h1⟩ ⟨p.2, h2⟩)
    (hf : ∀ p ∈ fs, ∃ (h1 : p.1 < n) (h2 : p.2 < n), ¬ G ⟨p.1, h1⟩ ⟨p.2, h2⟩) :
    CTGood n (edgesA es) (edgesD es) (edgesA fs) G :=
  ctGood_foldl_forbs hn hG (edgesA es) (edgesD es) fs 0
    (ctGood_foldl_edges hn hG es 0 0 ctGood_zero hchk he) hf

def listGet (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

def petersenBfsAdj : List ℕ := [14, 49, 193, 769, 322, 642, 532, 292, 152, 104]

lemma bit_petersenBfsAdj_eq_petTarget :
    ∀ u v : Fin 10, bit (listGet petersenBfsAdj u.1) v.1 = bit (row petTarget u.1) v.1 := by
  decide +kernel

end G5
end PetH2

namespace PetH2
namespace G5

open Finset
structure CubicGirth5V (V : Type) [Fintype V] [DecidableEq V] (G : V → V → Prop) [DecidableRel G] : Prop where
  symm : ∀ a b, G a b → G b a
  loopless : ∀ a, ¬ G a a
  deg3 : ∀ a, (Finset.univ.filter (fun b : V => G a b)).card = 3
  noTri : ∀ a b c, G a b → G b c → G c a → False
  noC4 : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    G a b → G b c → G c d → G d a → False

lemma cubicGirth5_of_equiv {V : Type} [Fintype V] [DecidableEq V]
    {G : V → V → Prop} [DecidableRel G] (hG : CubicGirth5V V G) {n : ℕ} (e : Fin n ≃ V) :
    CubicGirth5 n (fun i j => G (e i) (e j)) := by
  refine ⟨fun a b h => hG.symm _ _ h, fun a => hG.loopless _, fun a => ?_,
    fun a b c h1 h2 h3 => hG.noTri _ _ _ h1 h2 h3,
    fun a b c d h1 h2 h3 h4 h5 h6 e1 e2 e3 e4 =>
      hG.noC4 _ _ _ _ (e.injective.ne h1) (e.injective.ne h2) (e.injective.ne h3)
        (e.injective.ne h4) (e.injective.ne h5) (e.injective.ne h6) e1 e2 e3 e4⟩
  have hc : (Finset.univ.filter (fun b : Fin n => G (e a) (e b))).card =
      (Finset.univ.filter (fun b : V => G (e a) b)).card := by
    apply Finset.card_bij (fun b _ => e b)
    · intro b hb; simp only [mem_filter, mem_univ, true_and] at hb ⊢; exact hb
    · intro b1 _ b2 _ h; exact e.injective h
    · intro b hb; simp only [mem_filter, mem_univ, true_and] at hb
      exact ⟨e.symm b, by simp [hb], e.apply_symm_apply b⟩
  rw [hc, hG.deg3 (e a)]

/- #### Bipartite 3-regular Hall 3-edge-coloring -/


lemma nbrs_of_deg3 {V : Type} [Fintype V] [DecidableEq V]
    {G : V → V → Prop} [DecidableRel G] (hG : CubicGirth5V V G) (v : V) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G v a ∧ G v b ∧ G v c ∧
      ∀ w : V, G v w ↔ w = a ∨ w = b ∨ w = c := by
  obtain ⟨a, b, c, hab, hac, hbc, hset⟩ := Finset.card_eq_three.mp (hG.deg3 v)
  have hiff : ∀ w : V, G v w ↔ w = a ∨ w = b ∨ w = c := by
    intro w
    have : w ∈ Finset.univ.filter (fun x : V => G v x) ↔ w ∈ ({a, b, c} : Finset V) := by rw [hset]
    simpa using this
  exact ⟨a, b, c, hab, hac, hbc, (hiff a).mpr (Or.inl rfl), (hiff b).mpr (Or.inr (Or.inl rfl)),
    (hiff c).mpr (Or.inr (Or.inr rfl)), hiff⟩

lemma two_other_nbrs {V : Type} [Fintype V] [DecidableEq V]
    {G : V → V → Prop} [DecidableRel G] (hG : CubicGirth5V V G) {v x : V} (hvx : G v x) :
    ∃ y z : V, y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ G v y ∧ G v z ∧
      ∀ w : V, G v w ↔ w = x ∨ w = y ∨ w = z := by
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc, hiff⟩ := nbrs_of_deg3 hG v
  rcases (hiff x).mp hvx with rfl | rfl | rfl
  · exact ⟨b, c, hab.symm, hac.symm, hbc, hb, hc, hiff⟩
  · exact ⟨a, c, hab, hbc.symm, hac, ha, hc, fun w => by rw [hiff w]; tauto⟩
  · exact ⟨a, b, hac, hbc, hab, ha, hb, fun w => by rw [hiff w]; tauto⟩

lemma third_nbr {V : Type} [Fintype V] [DecidableEq V]
    {G : V → V → Prop} [DecidableRel G] (hG : CubicGirth5V V G) {v x y : V}
    (hxy : x ≠ y) (hvx : G v x) (hvy : G v y) :
    ∃ z : V, z ≠ x ∧ z ≠ y ∧ G v z ∧ ∀ w : V, G v w ↔ w = x ∨ w = y ∨ w = z := by
  obtain ⟨a, b, hax, hbx, hab, hva, hvb, hiff⟩ := two_other_nbrs hG hvx
  rcases (hiff y).mp hvy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨b, hbx, hab.symm, hvb, hiff⟩
  · exact ⟨a, hax, hab, hva, fun w => by rw [hiff w]; tauto⟩

structure BfsTree (V : Type) (G : V → V → Prop) where
  vec : Fin 10 → V
  inj : Function.Injective vec
  e01 : G (vec 0) (vec 1)
  e02 : G (vec 0) (vec 2)
  e03 : G (vec 0) (vec 3)
  e14 : G (vec 1) (vec 4)
  e15 : G (vec 1) (vec 5)
  e26 : G (vec 2) (vec 6)
  e27 : G (vec 2) (vec 7)
  e38 : G (vec 3) (vec 8)
  e39 : G (vec 3) (vec 9)

lemma buildBfs {V : Type} [Fintype V] [DecidableEq V]
    {G : V → V → Prop} [DecidableRel G] (hG : CubicGirth5V V G)
    (v0 v1 v2 v4 v6 : V) (h12 : v1 ≠ v2)
    (h01 : G v0 v1) (h02 : G v0 v2) (h14 : G v1 v4) (h26 : G v2 v6)
    (h40 : v4 ≠ v0) (h60 : v6 ≠ v0) :
    ∃ T : BfsTree V G, T.vec 0 = v0 ∧ T.vec 1 = v1 ∧ T.vec 2 = v2 ∧
      T.vec 4 = v4 ∧ T.vec 6 = v6 := by
  obtain ⟨v3, h31, h32, h03, _⟩ := third_nbr hG h12 h01 h02
  obtain ⟨v5, h50, h54, h15, _⟩ := third_nbr hG h40.symm (hG.symm _ _ h01) h14
  obtain ⟨v7, h70, h76, h27, _⟩ := third_nbr hG h60.symm (hG.symm _ _ h02) h26
  obtain ⟨v8, v9, h80, h90, h89, h38, h39, _⟩ := two_other_nbrs hG (hG.symm _ _ h03)
  have h01_ne : v0 ≠ v1 := fun h => hG.loopless v0 (h ▸ h01)
  have h02_ne : v0 ≠ v2 := fun h => hG.loopless v0 (h ▸ h02)
  have h03_ne : v0 ≠ v3 := fun h => hG.loopless v0 (h ▸ h03)
  have hno_n1 : ∀ x y, G v0 x → G v0 y → ¬ G x y :=
    fun x y hx hy hxy => hG.noTri v0 x y hx hxy (hG.symm _ _ hy)
  have hnot_in_n1 : ∀ p x, G v0 p → G p x → x ≠ v0 → x ≠ v1 ∧ x ≠ v2 ∧ x ≠ v3 := by
    intro p x hp hpx hx0
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact hno_n1 p v1 hp h01 (h ▸ hpx)
    · intro h; exact hno_n1 p v2 hp h02 (h ▸ hpx)
    · intro h; exact hno_n1 p v3 hp h03 (h ▸ hpx)
  have hdisj : ∀ p q x, p ≠ q → G v0 p → G v0 q → G p x → G q x → x ≠ v0 → False := by
    intro p q x hpq hp hq hpx hqx hx0
    have hp0 : p ≠ v0 := fun h => hG.loopless v0 (h ▸ hp)
    have hq0 : q ≠ v0 := fun h => hG.loopless v0 (h ▸ hq)
    have hxp : x ≠ p := fun h => hG.loopless p (h ▸ hpx)
    have hxq : x ≠ q := fun h => hG.loopless q (h ▸ hqx)
    exact hG.noC4 v0 p x q hp0.symm hx0.symm hq0.symm hxp.symm hpq hxq
      hp hpx (hG.symm _ _ hqx) (hG.symm _ _ hq)
  obtain ⟨h41, h42, h43⟩ := hnot_in_n1 v1 v4 h01 h14 h40
  obtain ⟨h51, h52, h53⟩ := hnot_in_n1 v1 v5 h01 h15 h50
  obtain ⟨h61, h62, h63⟩ := hnot_in_n1 v2 v6 h02 h26 h60
  obtain ⟨h71, h72, h73⟩ := hnot_in_n1 v2 v7 h02 h27 h70
  obtain ⟨h81, h82, h83⟩ := hnot_in_n1 v3 v8 h03 h38 h80
  obtain ⟨h91, h92, h93⟩ := hnot_in_n1 v3 v9 h03 h39 h90
  have h46 : v4 ≠ v6 := fun h => hdisj v1 v2 v4 h12 h01 h02 h14 (h ▸ h26) h40
  have h47 : v4 ≠ v7 := fun h => hdisj v1 v2 v4 h12 h01 h02 h14 (h ▸ h27) h40
  have h48 : v4 ≠ v8 := fun h => hdisj v1 v3 v4 h31.symm h01 h03 h14 (h ▸ h38) h40
  have h49 : v4 ≠ v9 := fun h => hdisj v1 v3 v4 h31.symm h01 h03 h14 (h ▸ h39) h40
  have h56 : v5 ≠ v6 := fun h => hdisj v1 v2 v5 h12 h01 h02 h15 (h ▸ h26) h50
  have h57 : v5 ≠ v7 := fun h => hdisj v1 v2 v5 h12 h01 h02 h15 (h ▸ h27) h50
  have h58 : v5 ≠ v8 := fun h => hdisj v1 v3 v5 h31.symm h01 h03 h15 (h ▸ h38) h50
  have h59 : v5 ≠ v9 := fun h => hdisj v1 v3 v5 h31.symm h01 h03 h15 (h ▸ h39) h50
  have h68 : v6 ≠ v8 := fun h => hdisj v2 v3 v6 h32.symm h02 h03 h26 (h ▸ h38) h60
  have h69 : v6 ≠ v9 := fun h => hdisj v2 v3 v6 h32.symm h02 h03 h26 (h ▸ h39) h60
  have h78 : v7 ≠ v8 := fun h => hdisj v2 v3 v7 h32.symm h02 h03 h27 (h ▸ h38) h70
  have h79 : v7 ≠ v9 := fun h => hdisj v2 v3 v7 h32.symm h02 h03 h27 (h ▸ h39) h70
  let vec : Fin 10 → V := fun i =>
    match i.1 with
    | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4
    | 5 => v5 | 6 => v6 | 7 => v7 | 8 => v8 | _ => v9
  have hinj : Function.Injective vec := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [vec] at hij
    all_goals first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
  exact ⟨⟨vec, hinj, h01, h02, h03, h14, h15, h26, h27, h38, h39⟩, rfl, rfl, rfl, rfl, rfl⟩

lemma card_ge_ten_of_girth5 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : V → V → Prop} [DecidableRel G] (hG : CubicGirth5V V G) :
    10 ≤ Fintype.card V := by
  obtain ⟨v0⟩ := ‹Nonempty V›
  obtain ⟨v1, v2, _, h12, _, _, h01, h02, _, _⟩ := nbrs_of_deg3 hG v0
  obtain ⟨v4, _, h40, _, _, h14, _, _⟩ := two_other_nbrs hG (hG.symm _ _ h01)
  obtain ⟨v6, _, h60, _, _, h26, _, _⟩ := two_other_nbrs hG (hG.symm _ _ h02)
  obtain ⟨T, _⟩ := buildBfs hG v0 v1 v2 v4 v6 h12 h01 h02 h14 h26 h40 h60
  simpa using Fintype.card_le_of_injective T.vec T.inj

def swap89Fin (i : Fin 10) : Fin 10 :=
  if i = 8 then 9 else if i = 9 then 8 else i

lemma swap89Fin_inj : Function.Injective swap89Fin := by
  decide

def swap89 {V : Type} {G : V → V → Prop} (T : BfsTree V G) : BfsTree V G where
  vec := fun i => T.vec (swap89Fin i)
  inj := T.inj.comp swap89Fin_inj
  e01 := T.e01
  e02 := T.e02
  e03 := T.e03
  e14 := T.e14
  e15 := T.e15
  e26 := T.e26
  e27 := T.e27
  e38 := T.e39
  e39 := T.e38

noncomputable def mkEquiv10 {V : Type} [Fintype V]
    (vec : Fin 10 → V) (hinj : Function.Injective vec) (hcard : Fintype.card V = 10) : Fin 10 ≃ V :=
  Equiv.ofBijective vec ((Fintype.bijective_iff_injective_and_card vec).mpr ⟨hinj, by rw [Fintype.card_fin, hcard]⟩)

noncomputable def mkEquiv12 {V : Type} [Fintype V]
    (vec : Fin 10 → V) (hinj : Function.Injective vec) (r0 r1 : V)
    (h01 : r0 ≠ r1) (hr0 : ∀ i, vec i ≠ r0) (hr1 : ∀ i, vec i ≠ r1)
    (hcard : Fintype.card V = 12) : Fin 12 ≃ V :=
  let f : Fin 12 → V := fun i =>
    if h : i.1 < 10 then vec ⟨i.1, h⟩ else if i.1 = 10 then r0 else r1
  have hfinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    by_cases ha : a.1 < 10 <;> by_cases hb : b.1 < 10
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact Fin.ext (congrArg (fun x : Fin 10 => x.1) (hinj hab))
    · simp only [ha, hb, ↓reduceDIte] at hab
      split_ifs at hab
      · exact absurd hab (hr0 _)
      · exact absurd hab (hr1 _)
    · simp only [ha, hb, ↓reduceDIte] at hab
      split_ifs at hab
      · exact absurd hab.symm (hr0 _)
      · exact absurd hab.symm (hr1 _)
    · simp only [ha, hb, ↓reduceDIte] at hab
      split_ifs at hab with ha10 hb10 hb10
      · exact Fin.ext (by omega)
      · exact absurd hab h01
      · exact absurd hab.symm h01
      · exact Fin.ext (by omega)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by rw [Fintype.card_fin, hcard]⟩)

noncomputable def mkEquiv14 {V : Type} [Fintype V]
    (vec : Fin 10 → V) (hinj : Function.Injective vec) (r0 r1 r2 r3 : V)
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h03 : r0 ≠ r3) (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3)
    (hr0 : ∀ i, vec i ≠ r0) (hr1 : ∀ i, vec i ≠ r1) (hr2 : ∀ i, vec i ≠ r2) (hr3 : ∀ i, vec i ≠ r3)
    (hcard : Fintype.card V = 14) : Fin 14 ≃ V :=
  let f : Fin 14 → V := fun i =>
    if h : i.1 < 10 then vec ⟨i.1, h⟩
    else if i.1 = 10 then r0
    else if i.1 = 11 then r1
    else if i.1 = 12 then r2
    else r3
  have hfinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    by_cases ha : a.1 < 10 <;> by_cases hb : b.1 < 10
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact Fin.ext (congrArg (fun x : Fin 10 => x.1) (hinj hab))
    · simp only [ha, hb, ↓reduceDIte] at hab
      split_ifs at hab
      · exact absurd hab (hr0 _)
      · exact absurd hab (hr1 _)
      · exact absurd hab (hr2 _)
      · exact absurd hab (hr3 _)
    · simp only [ha, hb, ↓reduceDIte] at hab
      split_ifs at hab
      · exact absurd hab.symm (hr0 _)
      · exact absurd hab.symm (hr1 _)
      · exact absurd hab.symm (hr2 _)
      · exact absurd hab.symm (hr3 _)
    · simp only [ha, hb, ↓reduceDIte] at hab
      have ha' : a.1 = 10 ∨ a.1 = 11 ∨ a.1 = 12 ∨ a.1 = 13 := by omega
      have hb' : b.1 = 10 ∨ b.1 = 11 ∨ b.1 = 12 ∨ b.1 = 13 := by omega
      rcases ha' with ha1 | ha1 | ha1 | ha1 <;> rcases hb' with hb1 | hb1 | hb1 | hb1 <;>
        simp [ha1, hb1] at hab
      all_goals first | exact Fin.ext (by omega) | exact absurd hab (by assumption) | exact absurd hab.symm (by assumption)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by rw [Fintype.card_fin, hcard]⟩)

lemma bfs_third_nbr_4 {V : Type} [Fintype V] [DecidableEq V]
    {G : V → V → Prop} [DecidableRel G] (hG : CubicGirth5V V G)
    (T : BfsTree V G) (h46 : G (T.vec 4) (T.vec 6)) :
    ∃ z : V, G (T.vec 4) z ∧ z ≠ T.vec 0 ∧ z ≠ T.vec 1 ∧ z ≠ T.vec 2 ∧ z ≠ T.vec 3 ∧
      z ≠ T.vec 4 ∧ z ≠ T.vec 5 ∧ z ≠ T.vec 6 ∧ z ≠ T.vec 7 ∧
      (∀ w, G (T.vec 4) w ↔ w = T.vec 1 ∨ w = T.vec 6 ∨ w = z) := by
  have h16 : T.vec 1 ≠ T.vec 6 := T.inj.ne (by decide)
  obtain ⟨z, hz1, hz6, h4z, hiff4⟩ := third_nbr hG h16 (hG.symm _ _ T.e14) h46
  have hz4 : z ≠ T.vec 4 := fun h => hG.loopless (T.vec 4) (h ▸ h4z)
  have hz0 : z ≠ T.vec 0 := fun h => hG.noTri (T.vec 0) (T.vec 1) (T.vec 4) T.e01 T.e14 (h ▸ h4z)
  have hz2 : z ≠ T.vec 2 := fun h => hG.noTri (T.vec 2) (T.vec 6) (T.vec 4) T.e26 (hG.symm _ _ h46) (h ▸ h4z)
  have hz5 : z ≠ T.vec 5 := fun h => hG.noTri (T.vec 1) (T.vec 4) (T.vec 5) T.e14 (h ▸ h4z) (hG.symm _ _ T.e15)
  have hz7 : z ≠ T.vec 7 := fun h =>
    hG.noC4 (T.vec 2) (T.vec 6) (T.vec 4) (T.vec 7)
      (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
      (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
      T.e26 (hG.symm _ _ h46) (h ▸ h4z) (hG.symm _ _ T.e27)
  have hz3 : z ≠ T.vec 3 := by
    intro h; subst h
    -- vec 3 has 3 distinct neighbors vec 0, vec 8, vec 9; none is vec 4!
    let S3 : Finset V := {T.vec 0, T.vec 8, T.vec 9}
    have hS3 : S3.card = 3 := by
      rw [card_insert_of_notMem (by simp [T.inj.ne (by decide : (0 : Fin 10) ≠ 8),
        T.inj.ne (by decide : (0 : Fin 10) ≠ 9)]), card_pair (T.inj.ne (by decide : (8 : Fin 10) ≠ 9))]
    have hsub : S3 ⊆ Finset.univ.filter (fun w => G (T.vec 3) w) := by
      intro w hw; simp only [S3, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · simp [hG.symm _ _ T.e03]
      · simp [T.e38]
      · simp [T.e39]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hS3, hG.deg3 (T.vec 3)])
    have hm : T.vec 4 ∈ S3 := by rw [heq]; simp [hG.symm _ _ h4z]
    simp only [S3, mem_insert, mem_singleton] at hm
    rcases hm with h' | h' | h' <;> exact absurd (T.inj h') (by decide)
  exact ⟨z, h4z, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7, hiff4⟩


structure KernelCerts : Prop where
  c10 : ∃ t : CTree, checkTree true false 10 (edgesA (bfs10Edges ++ [(4,6),(4,8)])) (edgesD (bfs10Edges ++ [(4,6),(4,8)])) 0 t = true
  g6_14 : ∃ t : CTree, checkTree false true 14 (edgesA g6Base) (edgesD g6Base) 0 t = true
  g6_16 : ∃ t : CTree, checkTree false true 16 (edgesA g6Base) (edgesD g6Base) 0 t = true
  c12_nc : ∃ t : CTree, checkTree false false 12 (edgesA c5Base) (edgesD c5Base) (edgesA c5NoChord) t = true
  c12_ch : ∃ t : CTree, checkTree false false 12 (edgesA (c5Base ++ [(5,7)])) (edgesD (c5Base ++ [(5,7)])) 0 t = true
  c14_nc : ∃ t : CTree, checkTree false false 14 (edgesA c5Base) (edgesD c5Base) (edgesA c5NoChord) t = true
  c14_ch : ∃ t : CTree, checkTree false false 14 (edgesA (c5Base ++ [(5,7)])) (edgesD (c5Base ++ [(5,7)])) 0 t = true
  c16_nc : ∃ t : CTree, checkTree false false 16 (edgesA c5Base) (edgesD c5Base) (edgesA c5NoChord) t = true
  c16_ch : ∃ t : CTree, checkTree false false 16 (edgesA (c5Base ++ [(5,7)])) (edgesD (c5Base ++ [(5,7)])) 0 t = true

lemma checkInit_all :
    checkInitEdges 10 0 0 (bfs10Edges ++ [(4,6),(4,8)]) = true ∧
    checkInitEdges 14 0 0 g6Base = true ∧
    checkInitEdges 16 0 0 g6Base = true ∧
    checkInitEdges 12 0 0 c5Base = true ∧
    checkInitEdges 12 0 0 (c5Base ++ [(5,7)]) = true ∧
    checkInitEdges 14 0 0 c5Base = true ∧
    checkInitEdges 14 0 0 (c5Base ++ [(5,7)]) = true ∧
    checkInitEdges 16 0 0 c5Base = true ∧
    checkInitEdges 16 0 0 (c5Base ++ [(5,7)]) = true := by
  decide +kernel

lemma col_of_cert_gen {V : Type} [Fintype V] [DecidableEq V]
    {G : V → V → Prop} [DecidableRel G] (hG : CubicGirth5V V G)
    {no5 : Bool} {n : ℕ} (hn16 : n ≤ 16) (es fs : List (ℕ × ℕ)) (e : Fin n ≃ V)
    (hcsi : checkInitEdges n 0 0 es = true)
    (hno5 : no5 = true → NoFiveCycle n (fun i j => G (e i) (e j)))
    (hcert : ∃ t : CTree, checkTree false no5 n (edgesA es) (edgesD es) (edgesA fs) t = true)
    (he : ∀ p ∈ es, ∃ (h1 : p.1 < n) (h2 : p.2 < n), G (e ⟨p.1, h1⟩) (e ⟨p.2, h2⟩))
    (hf : ∀ p ∈ fs, ∃ (h1 : p.1 < n) (h2 : p.2 < n), ¬ G (e ⟨p.1, h1⟩) (e ⟨p.2, h2⟩)) :
    ∃ col : Sym2 V → Fin 3, ∀ u : V, ∀ c : Fin 3, ∃ v : V, G u v ∧ col s(u, v) = c := by
  let Gn : Fin n → Fin n → Prop := fun i j => G (e i) (e j)
  have hGn : CubicGirth5 n Gn := cubicGirth5_of_equiv hG e
  have hgood : CTGood n (edgesA es) (edgesD es) (edgesA fs) Gn :=
    ctGood_edges_forbs hn16 hGn es fs hcsi he hf
  obtain ⟨t, ht⟩ := hcert
  have hres := checkTree_sound false no5 n hn16 t _ _ _ ht Gn hGn hno5 hgood
  simp only [Bool.false_eq_true, ↓reduceIte] at hres
  obtain ⟨colN, hcolN⟩ := hres
  refine ⟨fun s => colN (Sym2.map e.symm s), fun u c => ?_⟩
  obtain ⟨v', hv', hcv'⟩ := hcolN (e.symm u) c
  refine ⟨e v', ?_, ?_⟩
  · simpa [Gn] using hv'
  · dsimp only; rw [Sym2.map_mk, e.symm_apply_apply]; exact hcv'

lemma extend_emb_equiv {V : Type} [Fintype V] [DecidableEq V] {k n : ℕ}
    (hk : k ≤ n) (hcard : Fintype.card V = n) (f : Fin k → V) (hf : Function.Injective f) :
    ∃ e : Fin n ≃ V, ∀ (i : ℕ) (hi : i < k), e ⟨i, by omega⟩ = f ⟨i, hi⟩ := by
  let S : Finset V := Finset.univ.image f
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hCompl : Fintype.card {v : V // v ∉ S} = n - k := by
    have h1 : Fintype.card {v : V // v ∉ S} = Sᶜ.card := by
      rw [← Fintype.card_coe]; apply Fintype.card_congr
      exact ⟨fun x => ⟨x.1, mem_compl.mpr x.2⟩, fun x => ⟨x.1, mem_compl.mp x.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [h1, card_compl, hcard, hScard]
  let eCompl : {v : V // v ∉ S} ≃ Fin (n - k) := Fintype.equivFinOfCardEq hCompl
  let g : Fin n → V := fun i =>
    if h : i.1 < k then f ⟨i.1, h⟩
    else (eCompl.symm ⟨i.1 - k, by omega⟩).1
  have hginj : Function.Injective g := by
    intro i j hij
    dsimp only [g] at hij
    by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
    · rw [dif_pos hi, dif_pos hj] at hij
      have hfk : (⟨i.1, hi⟩ : Fin k) = ⟨j.1, hj⟩ := hf hij
      exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hfk)
    · rw [dif_pos hi, dif_neg hj] at hij
      exfalso
      have hmem : (eCompl.symm ⟨j.1 - k, by omega⟩).1 ∈ S := by
        rw [← hij]; exact mem_image.mpr ⟨⟨i.1, hi⟩, mem_univ _, rfl⟩
      exact (eCompl.symm ⟨j.1 - k, by omega⟩).2 hmem
    · rw [dif_neg hi, dif_pos hj] at hij
      exfalso
      have hmem : (eCompl.symm ⟨i.1 - k, by omega⟩).1 ∈ S := by
        rw [hij]; exact mem_image.mpr ⟨⟨j.1, hj⟩, mem_univ _, rfl⟩
      exact (eCompl.symm ⟨i.1 - k, by omega⟩).2 hmem
    · rw [dif_neg hi, dif_neg hj] at hij
      have hsub := eCompl.symm.injective (Subtype.ext hij)
      have hval : i.1 - k = j.1 - k := congrArg Fin.val hsub
      exact Fin.ext (by omega)
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, by rw [Fintype.card_fin, hcard]⟩
  refine ⟨Equiv.ofBijective g hbij, fun i hi => ?_⟩
  change g ⟨i, by omega⟩ = f ⟨i, hi⟩
  dsimp only [g]; rw [dif_pos hi]

lemma girth5_ten {V : Type} [Fintype V] [DecidableEq V]
    {G : V → V → Prop} [DecidableRel G] (hG : CubicGirth5V V G)
    (hcard : Fintype.card V = 10) (certs : KernelCerts) :
    ∃ ψ : V ≃ Fin 10, ∀ u v : V, G u v ↔ bit (listGet petersenBfsAdj (ψ u).1) (ψ v).1 = true := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h5 : ∃ a b c d e : V,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
      G a b ∧ G b c ∧ G c d ∧ G d e ∧ G e a := by
    by_contra hno5
    push Not at hno5
    obtain ⟨v0⟩ := ‹Nonempty V›
    obtain ⟨v1, v2, _, h12, _, _, h01, h02, _, _⟩ := nbrs_of_deg3 hG v0
    obtain ⟨v4, _, h40, _, _, h14, _, _⟩ := two_other_nbrs hG (hG.symm _ _ h01)
    obtain ⟨v6, _, h60, _, _, h26, _, _⟩ := two_other_nbrs hG (hG.symm _ _ h02)
    obtain ⟨T, _⟩ := buildBfs hG v0 v1 v2 v4 v6 h12 h01 h02 h14 h26 h40 h60
    obtain ⟨z, _, hz1, _, _, h4z, _, _⟩ := two_other_nbrs hG (hG.symm _ _ T.e14)
    have hbij : Function.Bijective T.vec :=
      (Fintype.bijective_iff_injective_and_card T.vec).mpr ⟨T.inj, by rw [Fintype.card_fin, hcard]⟩
    obtain ⟨k, rfl⟩ := hbij.2 z
    fin_cases k
    · exact hG.noTri (T.vec 0) (T.vec 1) (T.vec 4) T.e01 T.e14 h4z
    · exact hz1 rfl
    · exact hG.noC4 (T.vec 0) (T.vec 1) (T.vec 4) (T.vec 2)
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        T.e01 T.e14 h4z (hG.symm _ _ T.e02)
    · exact hG.noC4 (T.vec 0) (T.vec 1) (T.vec 4) (T.vec 3)
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        T.e01 T.e14 h4z (hG.symm _ _ T.e03)
    · exact hG.loopless (T.vec 4) h4z
    · exact hG.noTri (T.vec 1) (T.vec 4) (T.vec 5) T.e14 h4z (hG.symm _ _ T.e15)
    · exact hno5 (T.vec 0) (T.vec 1) (T.vec 4) (T.vec 6) (T.vec 2)
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        T.e01 T.e14 h4z (hG.symm _ _ T.e26) (hG.symm _ _ T.e02)
    · exact hno5 (T.vec 0) (T.vec 1) (T.vec 4) (T.vec 7) (T.vec 2)
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        T.e01 T.e14 h4z (hG.symm _ _ T.e27) (hG.symm _ _ T.e02)
    · exact hno5 (T.vec 0) (T.vec 1) (T.vec 4) (T.vec 8) (T.vec 3)
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        T.e01 T.e14 h4z (hG.symm _ _ T.e38) (hG.symm _ _ T.e03)
    · exact hno5 (T.vec 0) (T.vec 1) (T.vec 4) (T.vec 9) (T.vec 3)
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        T.e01 T.e14 h4z (hG.symm _ _ T.e39) (hG.symm _ _ T.e03)
  obtain ⟨a, b, c, d, e, _, hac, had, _, _, _, hbe, _, _, _, hab, hbc, hcd, hde, hea⟩ := h5
  obtain ⟨T0, h0, h1, h2, h4, h6⟩ :=
    buildBfs hG a b e c d hbe hab (hG.symm _ _ hea) hbc (hG.symm _ _ hde) hac.symm had.symm
  have h46 : G (T0.vec 4) (T0.vec 6) := by rw [h4, h6]; exact hcd
  obtain ⟨z, h4z, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7, _⟩ := bfs_third_nbr_4 hG T0 h46
  have hbij : Function.Bijective T0.vec :=
    (Fintype.bijective_iff_injective_and_card T0.vec).mpr ⟨T0.inj, by rw [Fintype.card_fin, hcard]⟩
  obtain ⟨k, rfl⟩ := hbij.2 z
  have hk89 : k = 8 ∨ k = 9 := by
    fin_cases k
    · exact absurd rfl hz0
    · exact absurd rfl hz1
    · exact absurd rfl hz2
    · exact absurd rfl hz3
    · exact absurd rfl hz4
    · exact absurd rfl hz5
    · exact absurd rfl hz6
    · exact absurd rfl hz7
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hT_ex : ∃ T : BfsTree V G, G (T.vec 4) (T.vec 6) ∧ G (T.vec 4) (T.vec 8) := by
    rcases hk89 with rfl | rfl
    · exact ⟨T0, h46, h4z⟩
    · exact ⟨swap89 T0, h46, h4z⟩
  obtain ⟨T, hT46, hT48⟩ := hT_ex
  let eqv : Fin 10 ≃ V := mkEquiv10 T.vec T.inj hcard
  let Gn : Fin 10 → Fin 10 → Prop := fun i j => G (eqv i) (eqv j)
  have hGn : CubicGirth5 10 Gn := cubicGirth5_of_equiv hG eqv
  have hgood : CTGood 10 (edgesA (bfs10Edges ++ [(4,6),(4,8)])) (edgesD (bfs10Edges ++ [(4,6),(4,8)])) 0 Gn := by
    apply ctGood_foldl_edges (by decide) hGn _ 0 0 ctGood_zero checkInit_all.1
    intro p hp
    simp only [bfs10Edges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
    · exact ⟨by decide, by decide, T.e01⟩
    · exact ⟨by decide, by decide, T.e02⟩
    · exact ⟨by decide, by decide, T.e03⟩
    · exact ⟨by decide, by decide, T.e14⟩
    · exact ⟨by decide, by decide, T.e15⟩
    · exact ⟨by decide, by decide, T.e26⟩
    · exact ⟨by decide, by decide, T.e27⟩
    · exact ⟨by decide, by decide, T.e38⟩
    · exact ⟨by decide, by decide, T.e39⟩
    · exact ⟨by decide, by decide, hT46⟩
    · exact ⟨by decide, by decide, hT48⟩
  obtain ⟨t, ht⟩ := certs.c10
  have hres := checkTree_sound true false 10 (by decide) t _ _ 0 ht Gn hGn (fun h => by cases h) hgood
  simp only [↓reduceIte] at hres
  obtain ⟨σ, hσ⟩ := hres
  let ψ : V ≃ Fin 10 := (σ.trans eqv).symm
  refine ⟨ψ, fun u v => ?_⟩
  have h1 := hσ (ψ u) (ψ v)
  have hu : eqv (σ (ψ u)) = u := (σ.trans eqv).apply_symm_apply u
  have hv : eqv (σ (ψ v)) = v := (σ.trans eqv).apply_symm_apply v
  dsimp only [Gn] at h1
  rw [hu, hv, ← bit_petersenBfsAdj_eq_petTarget (ψ u) (ψ v)] at h1
  exact h1.symm

structure C5Tree (V : Type) (G : V → V → Prop) where
  vec : Fin 10 → V
  inj : Function.Injective vec
  e01 : G (vec 0) (vec 1)
  e12 : G (vec 1) (vec 2)
  e23 : G (vec 2) (vec 3)
  e34 : G (vec 3) (vec 4)
  e40 : G (vec 4) (vec 0)
  e05 : G (vec 0) (vec 5)
  e16 : G (vec 1) (vec 6)
  e27 : G (vec 2) (vec 7)
  e38 : G (vec 3) (vec 8)
  e49 : G (vec 4) (vec 9)

lemma buildC5 {V : Type} [Fintype V] [DecidableEq V]
    {G : V → V → Prop} [DecidableRel G] (hG : CubicGirth5V V G)
    (a b c d e : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (e01 : G a b) (e12 : G b c) (e23 : G c d) (e34 : G d e) (e40 : G e a) :
    ∃ T : C5Tree V G, T.vec 0 = a ∧ T.vec 1 = b ∧ T.vec 2 = c ∧ T.vec 3 = d ∧ T.vec 4 = e := by
  obtain ⟨v5, h5b, h5e, h05, _⟩ := third_nbr hG hbe e01 (hG.symm _ _ e40)
  obtain ⟨v6, h6c, h6a, h16, _⟩ := third_nbr hG hac.symm e12 (hG.symm _ _ e01)
  obtain ⟨v7, h7d, h7b, h27, _⟩ := third_nbr hG hbd.symm e23 (hG.symm _ _ e12)
  obtain ⟨v8, h8e, h8c, h38, _⟩ := third_nbr hG hce.symm e34 (hG.symm _ _ e23)
  obtain ⟨v9, h9a, h9d, h49, _⟩ := third_nbr hG had e40 (hG.symm _ _ e34)
  have h5a : v5 ≠ a := fun h => hG.loopless a (h ▸ h05)
  have h5c : v5 ≠ c := fun h => hG.noTri a b c e01 e12 (hG.symm _ _ (h ▸ h05))
  have h5d : v5 ≠ d := fun h => hG.noTri a d e (h ▸ h05) e34 e40
  have h6b : v6 ≠ b := fun h => hG.loopless b (h ▸ h16)
  have h6d : v6 ≠ d := fun h => hG.noTri b c d e12 e23 (hG.symm _ _ (h ▸ h16))
  have h6e : v6 ≠ e := fun h => hG.noTri b e a (h ▸ h16) e40 e01
  have h7c : v7 ≠ c := fun h => hG.loopless c (h ▸ h27)
  have h7e : v7 ≠ e := fun h => hG.noTri c d e e23 e34 (hG.symm _ _ (h ▸ h27))
  have h7a : v7 ≠ a := fun h => hG.noTri c a b (h ▸ h27) e01 e12
  have h8d : v8 ≠ d := fun h => hG.loopless d (h ▸ h38)
  have h8a : v8 ≠ a := fun h => hG.noTri d e a e34 e40 (hG.symm _ _ (h ▸ h38))
  have h8b : v8 ≠ b := fun h => hG.noTri d b c (h ▸ h38) e12 e23
  have h9e : v9 ≠ e := fun h => hG.loopless e (h ▸ h49)
  have h9b : v9 ≠ b := fun h => hG.noTri e a b e40 e01 (hG.symm _ _ (h ▸ h49))
  have h9c : v9 ≠ c := fun h => hG.noTri e c d (h ▸ h49) e23 e34
  have h56 : v5 ≠ v6 := fun h => hG.noTri a b v5 e01 (h ▸ h16) (hG.symm _ _ h05)
  have h67 : v6 ≠ v7 := fun h => hG.noTri b c v6 e12 (h ▸ h27) (hG.symm _ _ h16)
  have h78 : v7 ≠ v8 := fun h => hG.noTri c d v7 e23 (h ▸ h38) (hG.symm _ _ h27)
  have h89 : v8 ≠ v9 := fun h => hG.noTri d e v8 e34 (h ▸ h49) (hG.symm _ _ h38)
  have h95 : v9 ≠ v5 := fun h => hG.noTri e a v9 e40 (h ▸ h05) (hG.symm _ _ h49)
  have h57 : v5 ≠ v7 := fun h => hG.noC4 a b c v5 hab hac h5a.symm hbc h5b.symm h5c.symm e01 e12 (h ▸ h27) (hG.symm _ _ h05)
  have h68 : v6 ≠ v8 := fun h => hG.noC4 b c d v6 hbc hbd h6b.symm hcd h6c.symm h6d.symm e12 e23 (h ▸ h38) (hG.symm _ _ h16)
  have h79 : v7 ≠ v9 := fun h => hG.noC4 c d e v7 hcd hce h7c.symm hde h7d.symm h7e.symm e23 e34 (h ▸ h49) (hG.symm _ _ h27)
  have h85 : v8 ≠ v5 := fun h => hG.noC4 d e a v8 hde had.symm h8d.symm hae.symm h8e.symm h8a.symm e34 e40 (h ▸ h05) (hG.symm _ _ h38)
  have h96 : v9 ≠ v6 := fun h => hG.noC4 e a b v9 hae.symm hbe.symm h9e.symm hab h9a.symm h9b.symm e40 e01 (h ▸ h16) (hG.symm _ _ h49)
  let vec : Fin 10 → V := ![a, b, c, d, e, v5, v6, v7, v8, v9]
  have hne_lt : ∀ i j : Fin 10, i.1 < j.1 → vec i ≠ vec j := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hlt
    dsimp only at hlt
    interval_cases i
    · interval_cases j
      · exact hab
      · exact hac
      · exact had
      · exact hae
      · exact h5a.symm
      · exact h6a.symm
      · exact h7a.symm
      · exact h8a.symm
      · exact h9a.symm
    · interval_cases j
      · exact hbc
      · exact hbd
      · exact hbe
      · exact h5b.symm
      · exact h6b.symm
      · exact h7b.symm
      · exact h8b.symm
      · exact h9b.symm
    · interval_cases j
      · exact hcd
      · exact hce
      · exact h5c.symm
      · exact h6c.symm
      · exact h7c.symm
      · exact h8c.symm
      · exact h9c.symm
    · interval_cases j
      · exact hde
      · exact h5d.symm
      · exact h6d.symm
      · exact h7d.symm
      · exact h8d.symm
      · exact h9d.symm
    · interval_cases j
      · exact h5e.symm
      · exact h6e.symm
      · exact h7e.symm
      · exact h8e.symm
      · exact h9e.symm
    · interval_cases j
      · exact h56
      · exact h57
      · exact h85.symm
      · exact h95.symm
    · interval_cases j
      · exact h67
      · exact h68
      · exact h96.symm
    · interval_cases j
      · exact h78
      · exact h79
    · interval_cases j
      · exact h89
    · omega
  have hinj : Function.Injective vec := by
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · exact absurd hij (hne_lt i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (hne_lt j i h)
  exact ⟨⟨vec, hinj, e01, e12, e23, e34, e40, h05, h16, h27, h38, h49⟩, rfl, rfl, rfl, rfl, rfl⟩

def rotC5Fin (i : Fin 10) : Fin 10 :=
  ![1, 2, 3, 4, 0, 6, 7, 8, 9, 5] i

lemma rotC5Fin_inj : Function.Injective rotC5Fin := by decide

def C5Tree.rot {V : Type} {G : V → V → Prop} (T : C5Tree V G) : C5Tree V G where
  vec i := T.vec (rotC5Fin i)
  inj := T.inj.comp rotC5Fin_inj
  e01 := T.e12
  e12 := T.e23
  e23 := T.e34
  e34 := T.e40
  e40 := T.e01
  e05 := T.e16
  e16 := T.e27
  e27 := T.e38
  e38 := T.e49
  e49 := T.e05

structure G6Tree (V : Type) (G : V → V → Prop) where
  vec : Fin 14 → V
  inj : Function.Injective vec
  e01 : G (vec 0) (vec 1)
  e02 : G (vec 0) (vec 2)
  e03 : G (vec 0) (vec 3)
  e14 : G (vec 1) (vec 4)
  e15 : G (vec 1) (vec 5)
  e26 : G (vec 2) (vec 6)
  e27 : G (vec 2) (vec 7)
  e38 : G (vec 3) (vec 8)
  e39 : G (vec 3) (vec 9)
  e4a : G (vec 4) (vec 10)
  e4b : G (vec 4) (vec 11)
  e5c : G (vec 5) (vec 12)
  e5d : G (vec 5) (vec 13)

lemma buildG6 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : V → V → Prop} [DecidableRel G] (hG : CubicGirth5V V G)
    (hno5 : ∀ a b c d e : V,
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      G a b → G b c → G c d → G d e → G e a → False) :
    Nonempty (G6Tree V G) := by
  obtain ⟨v0⟩ := ‹Nonempty V›
  obtain ⟨v1, v2, _, h12, _, _, h01, h02, _, _⟩ := nbrs_of_deg3 hG v0
  obtain ⟨v4, _, h40, _, _, h14, _, _⟩ := two_other_nbrs hG (hG.symm _ _ h01)
  obtain ⟨v6, _, h60, _, _, h26, _, _⟩ := two_other_nbrs hG (hG.symm _ _ h02)
  obtain ⟨T, _⟩ := buildBfs hG v0 v1 v2 v4 v6 h12 h01 h02 h14 h26 h40 h60
  obtain ⟨v10, v11, h10_1, h11_1, h10_11, h4_10, h4_11, _⟩ := two_other_nbrs hG (hG.symm _ _ T.e14)
  obtain ⟨v12, v13, h12_1, h13_1, h12_13, h5_12, h5_13, _⟩ := two_other_nbrs hG (hG.symm _ _ T.e15)
  have hne4 : ∀ x : V, G (T.vec 4) x → x ≠ T.vec 1 → ∀ i : Fin 10, x ≠ T.vec i := by
    intro x h4x hx1 i hxi
    subst hxi
    fin_cases i
    · exact hG.noTri (T.vec 0) (T.vec 1) (T.vec 4) T.e01 T.e14 h4x
    · exact hx1 rfl
    · exact hG.noC4 (T.vec 0) (T.vec 1) (T.vec 4) (T.vec 2)
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        T.e01 T.e14 h4x (hG.symm _ _ T.e02)
    · exact hG.noC4 (T.vec 0) (T.vec 1) (T.vec 4) (T.vec 3)
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        T.e01 T.e14 h4x (hG.symm _ _ T.e03)
    · exact hG.loopless (T.vec 4) h4x
    · exact hG.noTri (T.vec 1) (T.vec 4) (T.vec 5) T.e14 h4x (hG.symm _ _ T.e15)
    · exact hno5 (T.vec 0) (T.vec 1) (T.vec 4) (T.vec 6) (T.vec 2)
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        T.e01 T.e14 h4x (hG.symm _ _ T.e26) (hG.symm _ _ T.e02)
    · exact hno5 (T.vec 0) (T.vec 1) (T.vec 4) (T.vec 7) (T.vec 2)
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        T.e01 T.e14 h4x (hG.symm _ _ T.e27) (hG.symm _ _ T.e02)
    · exact hno5 (T.vec 0) (T.vec 1) (T.vec 4) (T.vec 8) (T.vec 3)
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        T.e01 T.e14 h4x (hG.symm _ _ T.e38) (hG.symm _ _ T.e03)
    · exact hno5 (T.vec 0) (T.vec 1) (T.vec 4) (T.vec 9) (T.vec 3)
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        T.e01 T.e14 h4x (hG.symm _ _ T.e39) (hG.symm _ _ T.e03)
  have hne5 : ∀ x : V, G (T.vec 5) x → x ≠ T.vec 1 → ∀ i : Fin 10, x ≠ T.vec i := by
    intro x h5x hx1 i hxi
    subst hxi
    fin_cases i
    · exact hG.noTri (T.vec 0) (T.vec 1) (T.vec 5) T.e01 T.e15 h5x
    · exact hx1 rfl
    · exact hG.noC4 (T.vec 0) (T.vec 1) (T.vec 5) (T.vec 2)
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        T.e01 T.e15 h5x (hG.symm _ _ T.e02)
    · exact hG.noC4 (T.vec 0) (T.vec 1) (T.vec 5) (T.vec 3)
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        T.e01 T.e15 h5x (hG.symm _ _ T.e03)
    · exact hG.noTri (T.vec 1) (T.vec 5) (T.vec 4) T.e15 h5x (hG.symm _ _ T.e14)
    · exact hG.loopless (T.vec 5) h5x
    · exact hno5 (T.vec 0) (T.vec 1) (T.vec 5) (T.vec 6) (T.vec 2)
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        T.e01 T.e15 h5x (hG.symm _ _ T.e26) (hG.symm _ _ T.e02)
    · exact hno5 (T.vec 0) (T.vec 1) (T.vec 5) (T.vec 7) (T.vec 2)
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        T.e01 T.e15 h5x (hG.symm _ _ T.e27) (hG.symm _ _ T.e02)
    · exact hno5 (T.vec 0) (T.vec 1) (T.vec 5) (T.vec 8) (T.vec 3)
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        T.e01 T.e15 h5x (hG.symm _ _ T.e38) (hG.symm _ _ T.e03)
    · exact hno5 (T.vec 0) (T.vec 1) (T.vec 5) (T.vec 9) (T.vec 3)
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        T.e01 T.e15 h5x (hG.symm _ _ T.e39) (hG.symm _ _ T.e03)
  have h45_disj : ∀ x y : V, G (T.vec 4) x → x ≠ T.vec 1 → G (T.vec 5) y → y ≠ T.vec 1 → x ≠ y := by
    intro x y h4x hx1 h5y hy1 hxy
    subst hxy
    exact hG.noC4 (T.vec 1) (T.vec 4) x (T.vec 5)
      (T.inj.ne (by decide)) (hne4 x h4x hx1 1).symm (T.inj.ne (by decide))
      (hne4 x h4x hx1 4).symm (T.inj.ne (by decide)) (hne4 x h4x hx1 5)
      T.e14 h4x (hG.symm _ _ h5y) (hG.symm _ _ T.e15)
  let vec : Fin 14 → V := fun i =>
    if h : i.1 < 10 then T.vec ⟨i.1, h⟩
    else if i.1 = 10 then v10
    else if i.1 = 11 then v11
    else if i.1 = 12 then v12
    else v13
  have hinj : Function.Injective vec := by
    intro i j hij
    by_cases hi : i.1 < 10 <;> by_cases hj : j.1 < 10
    · simp only [vec, dif_pos hi, dif_pos hj] at hij
      exact Fin.ext (congrArg (Fin.val : Fin 10 → ℕ) (T.inj hij))
    · simp only [vec, dif_pos hi, dif_neg hj] at hij
      have hcases : j.1 = 10 ∨ j.1 = 11 ∨ j.1 = 12 ∨ j.1 = 13 := by omega
      rcases hcases with h | h | h | h <;> simp only [h, ↓reduceIte] at hij
      · exact absurd hij.symm (hne4 v10 h4_10 h10_1 ⟨i.1, hi⟩)
      · exact absurd hij.symm (hne4 v11 h4_11 h11_1 ⟨i.1, hi⟩)
      · exact absurd hij.symm (hne5 v12 h5_12 h12_1 ⟨i.1, hi⟩)
      · exact absurd hij.symm (hne5 v13 h5_13 h13_1 ⟨i.1, hi⟩)
    · simp only [vec, dif_neg hi, dif_pos hj] at hij
      have hcases : i.1 = 10 ∨ i.1 = 11 ∨ i.1 = 12 ∨ i.1 = 13 := by omega
      rcases hcases with h | h | h | h <;> simp only [h, ↓reduceIte] at hij
      · exact absurd hij (hne4 v10 h4_10 h10_1 ⟨j.1, hj⟩)
      · exact absurd hij (hne4 v11 h4_11 h11_1 ⟨j.1, hj⟩)
      · exact absurd hij (hne5 v12 h5_12 h12_1 ⟨j.1, hj⟩)
      · exact absurd hij (hne5 v13 h5_13 h13_1 ⟨j.1, hj⟩)
    · simp only [vec, dif_neg hi, dif_neg hj] at hij
      have hci : i.1 = 10 ∨ i.1 = 11 ∨ i.1 = 12 ∨ i.1 = 13 := by omega
      have hcj : j.1 = 10 ∨ j.1 = 11 ∨ j.1 = 12 ∨ j.1 = 13 := by omega
      rcases hci with h1 | h1 | h1 | h1 <;> rcases hcj with h2 | h2 | h2 | h2 <;>
        simp only [h1, h2, ↓reduceIte] at hij
      · exact Fin.ext (by omega)
      · exact absurd hij h10_11
      · exact absurd hij (h45_disj v10 v12 h4_10 h10_1 h5_12 h12_1)
      · exact absurd hij (h45_disj v10 v13 h4_10 h10_1 h5_13 h13_1)
      · exact absurd hij.symm h10_11
      · exact Fin.ext (by omega)
      · exact absurd hij (h45_disj v11 v12 h4_11 h11_1 h5_12 h12_1)
      · exact absurd hij (h45_disj v11 v13 h4_11 h11_1 h5_13 h13_1)
      · exact absurd hij.symm (h45_disj v10 v12 h4_10 h10_1 h5_12 h12_1)
      · exact absurd hij.symm (h45_disj v11 v12 h4_11 h11_1 h5_12 h12_1)
      · exact Fin.ext (by omega)
      · exact absurd hij h12_13
      · exact absurd hij.symm (h45_disj v10 v13 h4_10 h10_1 h5_13 h13_1)
      · exact absurd hij.symm (h45_disj v11 v13 h4_11 h11_1 h5_13 h13_1)
      · exact absurd hij.symm h12_13
      · exact Fin.ext (by omega)
  exact ⟨⟨vec, hinj, T.e01, T.e02, T.e03, T.e14, T.e15, T.e26, T.e27, T.e38, T.e39,
    h4_10, h4_11, h5_12, h5_13⟩⟩

lemma girth5_even_ge12 {V : Type} [Fintype V] [DecidableEq V]
    {G : V → V → Prop} [DecidableRel G] (hG : CubicGirth5V V G)
    (hcard : Fintype.card V = 12 ∨ Fintype.card V = 14 ∨ Fintype.card V = 16)
    (certs : KernelCerts) :
    ∃ col : Sym2 V → Fin 3, ∀ u : V, ∀ c : Fin 3, ∃ v : V, G u v ∧ col s(u, v) = c := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases h5 : ∃ a b c d e : V,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
      G a b ∧ G b c ∧ G c d ∧ G d e ∧ G e a
  · obtain ⟨a, b, c, d, e, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde, e01, e12, e23, e34, e40⟩ := h5
    obtain ⟨T0, _⟩ := buildC5 hG a b c d e hab hac had hae hbc hbd hbe hcd hce hde e01 e12 e23 e34 e40
    by_cases hch : G (T0.vec 5) (T0.vec 7) ∨ G (T0.vec 6) (T0.vec 8) ∨ G (T0.vec 7) (T0.vec 9) ∨
        G (T0.vec 8) (T0.vec 5) ∨ G (T0.vec 9) (T0.vec 6)
    · obtain ⟨T, hT57⟩ : ∃ T : C5Tree V G, G (T.vec 5) (T.vec 7) := by
        rcases hch with h | h | h | h | h
        · exact ⟨T0, h⟩
        · exact ⟨T0.rot, h⟩
        · exact ⟨T0.rot.rot, h⟩
        · exact ⟨T0.rot.rot.rot, h⟩
        · exact ⟨T0.rot.rot.rot.rot, h⟩
      have runCh : ∀ (n : ℕ) (hn16 : n ≤ 16) (h10 : 10 ≤ n), Fintype.card V = n →
          checkInitEdges n 0 0 (c5Base ++ [(5,7)]) = true →
          (∃ t : CTree, checkTree false false n (edgesA (c5Base ++ [(5,7)])) (edgesD (c5Base ++ [(5,7)])) 0 t = true) →
          ∃ col : Sym2 V → Fin 3, ∀ u : V, ∀ c : Fin 3, ∃ v : V, G u v ∧ col s(u, v) = c := by
        intro n hn16 h10 hcn hcsi hcert
        obtain ⟨eqv, heqv⟩ := extend_emb_equiv h10 hcn T.vec T.inj
        apply col_of_cert_gen hG hn16 (c5Base ++ [(5,7)]) [] eqv hcsi (fun h => by cases h) hcert
        · intro p hp
          simp only [c5Base, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl
          · exact ⟨by omega, by omega, by rw [heqv 0 (by omega), heqv 1 (by omega)]; exact T.e01⟩
          · exact ⟨by omega, by omega, by rw [heqv 1 (by omega), heqv 2 (by omega)]; exact T.e12⟩
          · exact ⟨by omega, by omega, by rw [heqv 2 (by omega), heqv 3 (by omega)]; exact T.e23⟩
          · exact ⟨by omega, by omega, by rw [heqv 3 (by omega), heqv 4 (by omega)]; exact T.e34⟩
          · exact ⟨by omega, by omega, by rw [heqv 4 (by omega), heqv 0 (by omega)]; exact T.e40⟩
          · exact ⟨by omega, by omega, by rw [heqv 0 (by omega), heqv 5 (by omega)]; exact T.e05⟩
          · exact ⟨by omega, by omega, by rw [heqv 1 (by omega), heqv 6 (by omega)]; exact T.e16⟩
          · exact ⟨by omega, by omega, by rw [heqv 2 (by omega), heqv 7 (by omega)]; exact T.e27⟩
          · exact ⟨by omega, by omega, by rw [heqv 3 (by omega), heqv 8 (by omega)]; exact T.e38⟩
          · exact ⟨by omega, by omega, by rw [heqv 4 (by omega), heqv 9 (by omega)]; exact T.e49⟩
          · exact ⟨by omega, by omega, by rw [heqv 5 (by omega), heqv 7 (by omega)]; exact hT57⟩
        · intro p hp; cases hp
      rcases hcard with h12 | h14 | h16
      · exact runCh 12 (by omega) (by omega) h12 checkInit_all.2.2.2.2.1 certs.c12_ch
      · exact runCh 14 (by omega) (by omega) h14 checkInit_all.2.2.2.2.2.2.1 certs.c14_ch
      · exact runCh 16 (by omega) (by omega) h16 checkInit_all.2.2.2.2.2.2.2.2 certs.c16_ch
    · push Not at hch
      obtain ⟨hn57, hn68, hn79, hn85, hn96⟩ := hch
      have runNc : ∀ (n : ℕ) (hn16 : n ≤ 16) (h10 : 10 ≤ n), Fintype.card V = n →
          checkInitEdges n 0 0 c5Base = true →
          (∃ t : CTree, checkTree false false n (edgesA c5Base) (edgesD c5Base) (edgesA c5NoChord) t = true) →
          ∃ col : Sym2 V → Fin 3, ∀ u : V, ∀ c : Fin 3, ∃ v : V, G u v ∧ col s(u, v) = c := by
        intro n hn16 h10 hcn hcsi hcert
        obtain ⟨eqv, heqv⟩ := extend_emb_equiv h10 hcn T0.vec T0.inj
        apply col_of_cert_gen hG hn16 c5Base c5NoChord eqv hcsi (fun h => by cases h) hcert
        · intro p hp
          simp only [c5Base, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by omega, by omega, by rw [heqv 0 (by omega), heqv 1 (by omega)]; exact T0.e01⟩
          · exact ⟨by omega, by omega, by rw [heqv 1 (by omega), heqv 2 (by omega)]; exact T0.e12⟩
          · exact ⟨by omega, by omega, by rw [heqv 2 (by omega), heqv 3 (by omega)]; exact T0.e23⟩
          · exact ⟨by omega, by omega, by rw [heqv 3 (by omega), heqv 4 (by omega)]; exact T0.e34⟩
          · exact ⟨by omega, by omega, by rw [heqv 4 (by omega), heqv 0 (by omega)]; exact T0.e40⟩
          · exact ⟨by omega, by omega, by rw [heqv 0 (by omega), heqv 5 (by omega)]; exact T0.e05⟩
          · exact ⟨by omega, by omega, by rw [heqv 1 (by omega), heqv 6 (by omega)]; exact T0.e16⟩
          · exact ⟨by omega, by omega, by rw [heqv 2 (by omega), heqv 7 (by omega)]; exact T0.e27⟩
          · exact ⟨by omega, by omega, by rw [heqv 3 (by omega), heqv 8 (by omega)]; exact T0.e38⟩
          · exact ⟨by omega, by omega, by rw [heqv 4 (by omega), heqv 9 (by omega)]; exact T0.e49⟩
        · intro p hp
          simp only [c5NoChord, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · exact ⟨by omega, by omega, by rw [heqv 5 (by omega), heqv 7 (by omega)]; exact hn57⟩
          · exact ⟨by omega, by omega, by rw [heqv 6 (by omega), heqv 8 (by omega)]; exact hn68⟩
          · exact ⟨by omega, by omega, by rw [heqv 7 (by omega), heqv 9 (by omega)]; exact hn79⟩
          · exact ⟨by omega, by omega, by rw [heqv 8 (by omega), heqv 5 (by omega)]; exact hn85⟩
          · exact ⟨by omega, by omega, by rw [heqv 9 (by omega), heqv 6 (by omega)]; exact hn96⟩
      rcases hcard with h12 | h14 | h16
      · exact runNc 12 (by omega) (by omega) h12 checkInit_all.2.2.2.1 certs.c12_nc
      · exact runNc 14 (by omega) (by omega) h14 checkInit_all.2.2.2.2.2.1 certs.c14_nc
      · exact runNc 16 (by omega) (by omega) h16 checkInit_all.2.2.2.2.2.2.2.1 certs.c16_nc
  · push Not at h5
    obtain ⟨T⟩ := buildG6 hG h5
    have hge14 : 14 ≤ Fintype.card V := by
      have h1 := Fintype.card_le_of_injective T.vec T.inj
      rwa [Fintype.card_fin] at h1
    have runG6 : ∀ (n : ℕ) (hn16 : n ≤ 16) (h14 : 14 ≤ n), Fintype.card V = n →
        checkInitEdges n 0 0 g6Base = true →
        (∃ t : CTree, checkTree false true n (edgesA g6Base) (edgesD g6Base) 0 t = true) →
        ∃ col : Sym2 V → Fin 3, ∀ u : V, ∀ c : Fin 3, ∃ v : V, G u v ∧ col s(u, v) = c := by
      intro n hn16 h14 hcn hcsi hcert
      obtain ⟨eqv, heqv⟩ := extend_emb_equiv h14 hcn T.vec T.inj
      apply col_of_cert_gen hG hn16 g6Base [] eqv hcsi
        (fun _ a b c d e hab hac had hae hbc hbd hbe hcd hce hde e1 e2 e3 e4 e5 =>
          h5 (eqv a) (eqv b) (eqv c) (eqv d) (eqv e)
            (eqv.injective.ne hab) (eqv.injective.ne hac) (eqv.injective.ne had) (eqv.injective.ne hae)
            (eqv.injective.ne hbc) (eqv.injective.ne hbd) (eqv.injective.ne hbe)
            (eqv.injective.ne hcd) (eqv.injective.ne hce) (eqv.injective.ne hde) e1 e2 e3 e4 e5)
        hcert
      · intro p hp
        simp only [g6Base, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨by omega, by omega, by rw [heqv 0 (by omega), heqv 1 (by omega)]; exact T.e01⟩
        · exact ⟨by omega, by omega, by rw [heqv 0 (by omega), heqv 2 (by omega)]; exact T.e02⟩
        · exact ⟨by omega, by omega, by rw [heqv 0 (by omega), heqv 3 (by omega)]; exact T.e03⟩
        · exact ⟨by omega, by omega, by rw [heqv 1 (by omega), heqv 4 (by omega)]; exact T.e14⟩
        · exact ⟨by omega, by omega, by rw [heqv 1 (by omega), heqv 5 (by omega)]; exact T.e15⟩
        · exact ⟨by omega, by omega, by rw [heqv 2 (by omega), heqv 6 (by omega)]; exact T.e26⟩
        · exact ⟨by omega, by omega, by rw [heqv 2 (by omega), heqv 7 (by omega)]; exact T.e27⟩
        · exact ⟨by omega, by omega, by rw [heqv 3 (by omega), heqv 8 (by omega)]; exact T.e38⟩
        · exact ⟨by omega, by omega, by rw [heqv 3 (by omega), heqv 9 (by omega)]; exact T.e39⟩
        · exact ⟨by omega, by omega, by rw [heqv 4 (by omega), heqv 10 (by omega)]; exact T.e4a⟩
        · exact ⟨by omega, by omega, by rw [heqv 4 (by omega), heqv 11 (by omega)]; exact T.e4b⟩
        · exact ⟨by omega, by omega, by rw [heqv 5 (by omega), heqv 12 (by omega)]; exact T.e5c⟩
        · exact ⟨by omega, by omega, by rw [heqv 5 (by omega), heqv 13 (by omega)]; exact T.e5d⟩
      · intro p hp; cases hp
    rcases hcard with h12 | h14 | h16
    · omega
    · exact runG6 14 (by omega) (by omega) h14 checkInit_all.2.1 certs.g6_14
    · exact runG6 16 (by omega) (by omega) h16 checkInit_all.2.2.1 certs.g6_16

end G5
end PetH2

namespace PetH2
open Finset

/- ### Part 3c: Kernel-Verified Girth >= 5 Certificates -/

def tree_c10 : G5.CTree := (.F 5 7 (.F 5 9 (.F 6 9 (.F 7 8 .P))))
theorem ok_c10 : G5.checkTree true false 10 (G5.edgesA (G5.bfs10Edges ++ [(4,6),(4,8)])) (G5.edgesD (G5.bfs10Edges ++ [(4,6),(4,8)])) 0 tree_c10 = true := by decide +kernel

def tree_g6_14 : G5.CTree := (.Y 6 10 [11] (.Y 6 12 [13] (.F 7 11 (.F 7 13 (.Y 10 8 [9] (.F 8 13 (.F 9 11 (.F 9 12 (.L 33096072331691521 24339041668403266)))) (.D 10)))) (.D 6)) (.F 6 12 (.D 6)))
theorem ok_g6_14 : G5.checkTree false true 14 (G5.edgesA G5.g6Base) (G5.edgesD G5.g6Base) 0 tree_g6_14 = true := by decide +kernel

def tree_g6_16 : G5.CTree := (.Y 6 10 [11] (.Y 6 12 [13] (.Y 7 14 [15] (.Y 10 8 [9] (.S 12 9 (.S 7 11 (.S 11 9 (.F 15 8 (.F 13 14 (.F 13 15 (.D 14)))) (.F 11 15 (.F 15 9 (.F 13 8 (.F 13 14 (.D 14)))))) (.S 7 13 (.S 11 9 (.S 11 14 (.F 14 15 (.F 13 8 (.D 15))) (.F 11 15 (.F 14 8 (.F 13 15 (.D 14))))) (.F 11 14 (.F 11 15 (.F 8 13 (.F 14 9 (.D 15)))))) (.F 7 15 (.Y 11 14 [15] (.F 11 9 (.F 14 13 (.F 13 8 (.D 15)))) (.D 11))))) (.F 12 15 (.S 7 11 (.S 8 13 (.F 13 14 (.F 9 11 (.F 9 15 (.D 14)))) (.F 8 14 (.F 13 9 (.F 9 11 (.D 13))))) (.F 7 13 (.S 8 13 (.S 9 11 (.S 9 14 (.F 11 15 (.D 14)) (.F 9 15 (.F 11 14 (.D 14)))) (.F 9 14 (.F 9 15 (.F 11 14 (.D 11))))) (.F 8 14 (.F 11 9 (.F 11 15 (.F 9 13 (.F 14 15 (.L 17254861047396468225 13211019488902877250))))))))))) (.F 10 15 (.Y 12 8 [9] (.S 7 11 (.S 8 11 (.S 9 13 (.S 9 14 (.F 13 15 (.D 14)) (.F 9 15 (.F 13 14 (.D 14)))) (.F 9 14 (.F 9 15 (.F 13 14 (.D 13))))) (.F 8 14 (.F 11 9 (.F 9 13 (.F 13 15 (.F 14 15 (.L 15561507587773597185 17246664776219725890))))))) (.F 7 13 (.S 8 11 (.F 11 14 (.F 9 13 (.F 9 15 (.D 14)))) (.F 8 14 (.F 11 9 (.F 9 13 (.D 11))))))) (.D 12)))) (.F 7 11 (.F 7 13 (.Y 10 8 [9] (.Y 8 14 [15] (.F 14 13 (.F 14 15 (.F 9 11 (.F 9 12 (.D 15))))) (.F 8 13 (.Y 9 14 [15] (.S 14 11 (.F 15 9 (.F 14 12 (.D 15))) (.F 14 12 (.F 14 15 (.F 9 11 (.D 15))))) (.F 9 11 (.F 9 12 (.D 14)))))) (.Y 10 14 [15] (.Y 11 8 [9] (.S 8 12 (.F 15 9 (.F 15 13 (.F 9 14 (.D 14)))) (.F 8 15 (.F 15 12 (.F 9 13 (.F 9 14 (.D 14)))))) (.F 11 15 (.Y 14 8 [9] (.F 14 13 (.F 8 15 (.D 9))) (.D 14)))) (.D 10)))))) (.Y 6 14 [15] (.Y 7 12 [13] (.Y 10 8 [9] (.S 7 11 (.S 11 9 (.S 12 8 (.F 15 9 (.F 13 14 (.F 13 15 (.D 14)))) (.F 12 15 (.F 15 8 (.F 13 9 (.F 13 14 (.D 14)))))) (.F 11 15 (.S 8 12 (.S 9 13 (.S 9 14 (.F 13 15 (.D 14)) (.F 9 15 (.F 13 14 (.D 14)))) (.F 9 14 (.F 9 15 (.F 13 14 (.D 13))))) (.F 8 13 (.F 12 9 (.F 9 14 (.F 13 15 (.F 14 15 (.L 15705587796830488065 13139243369338343490))))))))) (.F 7 15 (.F 11 9 (.F 11 15 (.F 12 8 (.F 13 9 (.F 13 14 (.D 14)))))))) (.F 10 15 (.F 7 11 (.Y 11 8 [9] (.S 8 13 (.F 14 9 (.F 9 12 (.F 13 15 (.D 14)))) (.F 8 14 (.F 14 13 (.F 9 12 (.F 9 15 (.D 13)))))) (.D 11))))) (.F 7 11 (.F 7 15 (.Y 10 8 [9] (.F 11 9 (.Y 14 12 [13] (.F 14 9 (.F 12 15 (.D 13))) (.D 14))) (.D 10))))) (.D 6))) (.Y 6 12 [13] (.Y 6 14 [15] (.Y 7 10 [11] (.Y 10 8 [9] (.S 7 13 (.S 11 9 (.S 11 14 (.F 14 15 (.F 9 13 (.F 12 8 (.D 15)))) (.F 11 15 (.S 8 12 (.F 14 9 (.F 13 15 (.D 14))) (.F 8 14 (.F 14 15 (.F 12 9 (.F 13 15 (.L 17254861047396468225 13283075999535304770)))))))) (.F 11 14 (.F 11 15 (.F 8 12 (.F 14 9 (.F 9 13 (.D 15))))))) (.F 7 15 (.F 11 9 (.F 11 14 (.F 12 8 (.F 13 9 (.F 13 15 (.D 14)))))))) (.F 10 15 (.F 7 13 (.Y 11 8 [9] (.F 11 14 (.F 8 13 (.F 9 12 (.F 9 15 (.D 14))))) (.D 11))))) (.F 7 13 (.F 7 15 (.Y 12 8 [9] (.F 13 9 (.Y 14 10 [11] (.F 14 9 (.F 10 15 (.D 11))) (.D 14))) (.D 12))))) (.D 6)) (.F 6 14 (.F 6 15 (.Y 7 10 [11] (.Y 7 12 [13] (.Y 10 8 [9] (.F 12 9 (.Y 11 14 [15] (.F 11 9 (.F 14 13 (.F 13 8 (.D 15)))) (.D 11))) (.D 10)) (.D 7)) (.F 7 12 (.D 7)))))))
theorem ok_g6_16 : G5.checkTree false true 16 (G5.edgesA G5.g6Base) (G5.edgesD G5.g6Base) 0 tree_g6_16 = true := by decide +kernel

def tree_c12_nc : G5.CTree := (.F 5 10 (.F 5 11 (.F 6 10 (.D 6))))
theorem ok_c12_nc : G5.checkTree false false 12 (G5.edgesA G5.c5Base) (G5.edgesD G5.c5Base) (G5.edgesA G5.c5NoChord) tree_c12_nc = true := by decide +kernel

def tree_c12_ch : G5.CTree := (.Y 5 10 [11] (.S 7 9 (.S 8 6 (.S 8 10 (.F 10 11 (.F 6 9 (.D 11))) (.F 8 11 (.F 10 6 (.F 9 11 (.D 10))))) (.F 8 10 (.F 8 11 (.F 10 6 (.F 6 9 (.D 11)))))) (.F 7 11 (.S 8 6 (.S 8 10 (.F 10 9 (.F 6 11 (.F 9 11 (.L 128946606252801 116150334685476)))) (.F 8 11 (.F 10 6 (.F 9 10 (.F 9 11 (.L 128946606252801 165697060634916)))))) (.F 8 10 (.F 8 11 (.S 6 9 (.S 6 10 (.F 9 11 (.L 147658198557441 129071176515876)) (.F 6 11 (.F 9 10 (.L 114668571534081 129071176515876)))) (.F 6 10 (.D 6)))))))) (.F 5 8 (.Y 6 10 [11] (.S 6 8 (.F 11 7 (.F 9 10 (.F 9 11 (.D 10)))) (.S 6 9 (.S 8 10 (.F 10 11 (.F 9 7 (.D 11))) (.F 8 11 (.F 10 7 (.F 9 11 (.D 10))))) (.F 6 11 (.Y 8 10 [11] (.F 10 9 (.F 9 7 (.D 11))) (.D 8))))) (.F 6 8 (.F 6 9 (.F 10 7 (.F 10 9 (.F 10 11 (.D 11)))))))))
theorem ok_c12_ch : G5.checkTree false false 12 (G5.edgesA (G5.c5Base ++ [(5,7)])) (G5.edgesD (G5.c5Base ++ [(5,7)])) 0 tree_c12_ch = true := by decide +kernel

def tree_c14_nc : G5.CTree := (.Y 5 10 [11,12,13] (.Y 5 11 [12,13] (.Y 6 10 [11] (.Y 6 12 [13] (.S 7 10 (.F 7 13 (.S 8 11 (.S 8 12 (.S 9 11 (.F 9 13 (.F 12 13 (.L 42879700069205761 33378646985048356))) (.F 9 12 (.F 9 13 (.F 11 13 (.L 42368422899828481 34153871369601316))))) (.F 8 13 (.S 9 11 (.F 9 12 (.F 12 13 (.L 37882286609483521 34153871369601316))) (.F 9 12 (.F 9 13 (.F 11 12 (.L 42368422899828481 34153871369601316))))))) (.F 8 12 (.F 8 13 (.S 9 11 (.S 9 12 (.F 11 13 (.L 37882286609483521 34153871369601316)) (.F 9 13 (.F 11 12 (.L 42879700069205761 33378646985048356)))) (.F 9 12 (.D 9))))))) (.S 7 11 (.S 7 12 (.S 10 8 (.F 8 13 (.S 9 11 (.F 9 13 (.F 12 13 (.L 37846623617360641 42598189121962276))) (.F 9 12 (.F 9 13 (.F 11 13 (.L 37846623617360641 42598189121962276)))))) (.S 8 11 (.F 8 13 (.S 9 10 (.F 9 13 (.F 12 13 (.L 37846623617360641 42598189121962276))) (.F 9 12 (.F 9 13 (.F 10 13 (.L 37846623617360641 42598189121962276)))))) (.F 8 12 (.F 8 13 (.S 9 10 (.F 9 13 (.F 11 13 (.L 37846623617360641 42598189121962276))) (.F 9 11 (.F 9 13 (.F 10 13 (.L 37846623617360641 42598189121962276))))))))) (.F 7 13 (.S 10 8 (.F 8 13 (.S 9 11 (.F 9 12 (.F 12 13 (.L 37846623617360641 34153871369601316))) (.F 9 12 (.F 9 13 (.F 11 12 (.L 37846623617360641 34153871369601316)))))) (.S 8 11 (.F 8 12 (.S 9 10 (.F 9 13 (.F 12 13 (.L 33871885292348161 42350798769783076))) (.F 9 12 (.F 9 13 (.F 10 13 (.L 33871885292348161 42350798769783076)))))) (.F 8 12 (.F 8 13 (.S 10 9 (.F 9 13 (.F 11 12 (.L 33871885292348161 42350798769783076))) (.F 10 13 (.F 9 11 (.F 9 12 (.L 37846623617360641 34153871369601316))))))))))) (.F 7 12 (.F 7 13 (.S 10 8 (.F 8 13 (.S 9 11 (.S 9 12 (.F 11 13 (.L 38094013969539841 33378646985048356)) (.F 9 13 (.F 11 12 (.L 38094013969539841 33378646985048356)))) (.F 9 12 (.D 9)))) (.S 8 11 (.S 8 12 (.S 9 10 (.F 9 13 (.F 11 13 (.L 33360608122970881 42598189121962276))) (.F 9 11 (.F 9 13 (.F 10 13 (.L 33360608122970881 42598189121962276))))) (.F 8 13 (.S 10 9 (.F 9 13 (.F 11 12 (.L 33360608122970881 42598189121962276))) (.F 10 13 (.F 9 11 (.F 9 12 (.L 38094013969539841 33378646985048356))))))) (.F 8 12 (.D 8)))))))) (.D 6)) (.F 6 12 (.F 6 13 (.Y 7 10 [11] (.Y 7 12 [13] (.S 10 8 (.F 8 13 (.S 9 11 (.S 9 12 (.F 11 13 (.L 37813638001140481 29156522082730276)) (.F 9 13 (.F 11 12 (.L 37813638001140481 29156522082730276)))) (.F 9 12 (.D 9)))) (.S 8 11 (.S 8 12 (.S 9 10 (.F 9 13 (.F 11 13 (.L 29138483220652801 42317813153562916))) (.F 9 11 (.F 9 13 (.F 10 13 (.L 29138483220652801 42317813153562916))))) (.F 8 13 (.S 10 9 (.F 9 13 (.F 11 12 (.L 29138483220652801 42317813153562916))) (.F 10 13 (.F 9 11 (.F 9 12 (.L 37813638001140481 29156522082730276))))))) (.F 8 12 (.D 8)))) (.D 7)) (.F 7 12 (.D 7)))))) (.D 5)) (.D 5))
theorem ok_c14_nc : G5.checkTree false false 14 (G5.edgesA G5.c5Base) (G5.edgesD G5.c5Base) (G5.edgesA G5.c5NoChord) tree_c14_nc = true := by decide +kernel

def tree_c14_ch : G5.CTree := (.Y 5 10 [11,12,13] (.Y 7 11 [12,13] (.Y 8 12 [13] (.S 8 6 (.S 10 6 (.S 10 9 (.F 13 9 (.F 11 12 (.F 11 13 (.D 12)))) (.F 10 13 (.S 9 11 (.S 9 12 (.F 11 13 (.D 12)) (.F 9 13 (.F 11 12 (.D 12)))) (.F 9 12 (.F 9 13 (.F 11 12 (.D 11))))))) (.S 10 9 (.S 10 12 (.S 12 11 (.F 11 13 (.F 13 6 (.F 9 13 (.L 52596540358337281 43846131983091556)))) (.F 12 13 (.D 13))) (.F 10 13 (.S 12 9 (.F 12 11 (.F 6 13 (.F 11 13 (.L 48357923033260801 29684356115104036)))) (.F 12 11 (.F 12 13 (.F 6 9 (.D 11))))))) (.F 10 12 (.F 10 13 (.S 12 9 (.F 9 11 (.F 13 6 (.F 11 13 (.L 52596540358337281 29684356115104036)))) (.F 12 11 (.F 11 9 (.F 13 6 (.F 9 13 (.L 43846144985614081 30008641712062756)))))))))) (.S 8 10 (.S 10 6 (.S 12 9 (.S 12 11 (.F 13 6 (.F 9 13 (.D 11))) (.F 12 13 (.F 13 6 (.F 9 11 (.D 11))))) (.F 12 11 (.F 12 13 (.F 13 6 (.F 9 11 (.D 9)))))) (.S 10 9 (.S 12 6 (.S 12 11 (.F 13 6 (.F 11 9 (.D 13))) (.F 12 13 (.F 13 9 (.F 6 11 (.D 11))))) (.F 12 11 (.F 12 13 (.F 13 6 (.F 6 9 (.D 11)))))) (.F 10 13 (.S 12 6 (.S 12 9 (.S 6 11 (.F 9 13 (.F 11 13 (.L 47407970806997761 42350798769783076))) (.F 6 13 (.F 9 11 (.F 11 13 (.L 51466259651961601 29684356115104036))))) (.F 12 11 (.S 6 9 (.F 9 13 (.F 11 13 (.L 51466259651961601 43846131983091556))) (.F 6 13 (.F 9 11 (.F 9 13 (.L 30338044229395201 42350798769783076))))))) (.F 12 9 (.F 12 11 (.S 6 9 (.F 6 13 (.F 11 13 (.L 29402370037850881 48358047603523876))) (.F 6 11 (.F 6 13 (.F 9 13 (.L 47407970806997761 29684356115104036))))))))))) (.S 8 11 (.S 11 6 (.S 12 9 (.S 12 10 (.F 13 6 (.F 9 13 (.D 10))) (.F 12 13 (.F 13 6 (.F 9 10 (.D 10))))) (.F 12 10 (.F 12 13 (.F 13 6 (.F 9 10 (.D 9)))))) (.S 11 9 (.S 12 6 (.S 12 10 (.F 13 6 (.F 10 9 (.D 13))) (.F 12 13 (.F 13 9 (.F 6 10 (.D 10))))) (.F 12 10 (.F 12 13 (.F 13 6 (.F 6 9 (.D 10)))))) (.F 11 13 (.S 12 6 (.S 12 9 (.S 6 10 (.F 9 13 (.F 10 13 (.L 52027019138507521 42350798769783076))) (.F 6 13 (.F 9 10 (.F 10 13 (.L 46880200947475201 29684356115104036))))) (.F 12 10 (.S 6 9 (.F 9 13 (.F 10 13 (.L 42368422899828481 52596664928600356))) (.F 6 13 (.F 9 10 (.F 9 13 (.L 29990602849985281 42350798769783076))))))) (.F 12 9 (.F 12 10 (.S 6 9 (.F 6 13 (.F 10 13 (.L 29402370037850881 52596664928600356))) (.F 6 10 (.F 6 13 (.F 9 13 (.L 52027019138507521 29684356115104036))))))))))) (.F 8 13 (.Y 10 12 [13] (.S 10 6 (.S 12 9 (.F 9 11 (.F 13 6 (.F 11 13 (.L 52027019138507521 29684356115104036)))) (.F 12 11 (.F 11 9 (.F 13 6 (.F 9 13 (.L 29402370037850881 43847232447873316)))))) (.F 10 9 (.S 12 6 (.F 6 11 (.F 13 9 (.F 11 13 (.L 38962626289017601 42350798769783076)))) (.F 12 11 (.F 11 6 (.F 13 6 (.F 9 13 (.L 29402370037850881 43466801441440036)))))))) (.F 10 6 (.F 10 9 (.Y 6 12 [13] (.F 12 11 (.F 11 9 (.D 13))) (.F 6 11 (.F 12 9 (.F 12 11 (.D 13)))))))))))) (.S 8 6 (.S 8 10 (.Y 10 12 [13] (.S 12 9 (.S 12 11 (.F 13 6 (.F 9 13 (.D 11))) (.F 12 13 (.F 13 6 (.F 9 11 (.D 11))))) (.F 12 11 (.F 12 13 (.F 13 6 (.F 9 11 (.D 9)))))) (.F 10 9 (.Y 6 12 [13] (.F 13 9 (.F 11 12 (.F 11 13 (.D 12)))) (.F 6 11 (.F 12 9 (.F 12 11 (.F 12 13 (.D 13)))))))) (.F 8 11 (.Y 10 12 [13] (.S 10 6 (.F 13 9 (.F 13 11 (.F 9 12 (.D 12)))) (.S 10 9 (.S 12 6 (.F 12 13 (.F 9 11 (.D 13))) (.F 12 11 (.F 12 13 (.F 9 6 (.D 13))))) (.F 10 13 (.Y 6 12 [13] (.F 12 9 (.F 9 11 (.D 13))) (.F 6 9 (.F 12 9 (.F 12 11 (.D 13)))))))) (.F 10 6 (.F 10 9 (.F 12 9 (.F 12 11 (.F 12 13 (.D 13))))))))) (.F 8 10 (.F 8 11 (.S 12 6 (.S 12 9 (.S 6 10 (.F 13 9 (.F 12 11 (.D 13))) (.S 6 11 (.F 13 9 (.F 12 10 (.D 13))) (.F 6 13 (.F 13 10 (.F 9 11 (.D 12)))))) (.S 12 10 (.F 12 13 (.F 13 9 (.F 6 11 (.D 9)))) (.F 12 11 (.F 12 13 (.F 13 9 (.F 6 10 (.D 9))))))) (.S 12 9 (.S 12 10 (.F 12 13 (.F 13 6 (.F 6 11 (.D 9)))) (.F 12 11 (.F 12 13 (.F 13 6 (.F 6 10 (.D 9)))))) (.F 12 10 (.D 12)))))))) (.F 7 9 (.Y 8 11 [12,13] (.Y 8 12 [13] (.Y 10 11 [12] (.S 10 6 (.S 11 9 (.F 12 6 (.F 12 13 (.D 13))) (.F 11 13 (.F 12 6 (.F 12 9 (.D 13))))) (.F 10 13 (.S 11 6 (.F 6 9 (.D 12)) (.F 11 9 (.F 6 12 (.F 6 13 (.D 12))))))) (.F 10 6 (.F 10 13 (.Y 13 11 [12] (.F 11 9 (.F 6 12 (.D 12))) (.F 11 6 (.F 11 9 (.D 12))))))) (.S 8 6 (.Y 10 12 [13] (.S 10 6 (.F 13 9 (.F 11 12 (.F 11 13 (.D 12)))) (.S 10 11 (.S 11 9 (.F 12 6 (.F 12 13 (.D 13))) (.F 11 13 (.F 12 6 (.F 12 9 (.D 13))))) (.F 10 13 (.Y 11 12 [13] (.F 11 9 (.F 6 13 (.D 12))) (.D 11))))) (.F 10 6 (.D 10))) (.F 8 10 (.Y 10 12 [13] (.S 11 6 (.S 11 9 (.F 12 6 (.F 12 13 (.D 13))) (.F 11 13 (.F 13 9 (.F 6 12 (.D 12))))) (.F 11 9 (.F 6 12 (.F 6 13 (.F 11 13 (.D 12)))))) (.F 10 6 (.Y 11 12 [13] (.S 11 9 (.F 12 6 (.F 12 13 (.D 13))) (.F 11 13 (.F 12 6 (.F 12 9 (.D 13))))) (.D 11))))))) (.F 8 6 (.F 8 10 (.Y 10 11 [12,13] (.Y 11 12 [13] (.S 11 9 (.F 12 6 (.F 12 13 (.D 13))) (.F 11 13 (.F 12 6 (.F 12 9 (.D 13))))) (.D 11)) (.D 10))))))) (.F 5 8 (.Y 6 10 [11,12,13] (.Y 6 11 [12,13] (.Y 8 10 [11] (.Y 10 12 [13] (.S 11 7 (.F 12 9 (.F 12 13 (.F 9 11 (.D 13)))) (.F 11 9 (.F 11 13 (.F 13 7 (.F 9 12 (.D 12)))))) (.F 10 9 (.Y 11 12 [13] (.S 11 7 (.F 12 9 (.F 12 13 (.D 13))) (.F 11 13 (.F 12 7 (.F 12 9 (.D 13))))) (.D 11)))) (.Y 8 12 [13] (.Y 12 10 [11] (.S 11 7 (.S 10 9 (.F 9 13 (.F 11 13 (.D 12))) (.F 10 13 (.F 11 9 (.F 12 9 (.D 13))))) (.F 11 9 (.F 11 13 (.F 10 7 (.F 9 12 (.D 13)))))) (.F 12 9 (.F 12 13 (.Y 13 10 [11] (.F 10 7 (.F 9 11 (.D 11))) (.F 10 7 (.F 10 9 (.D 11))))))) (.D 8))) (.S 6 8 (.Y 9 11 [12,13] (.Y 11 12 [13] (.S 12 7 (.S 9 10 (.F 10 13 (.D 11)) (.F 9 13 (.F 11 10 (.D 10)))) (.F 12 10 (.F 12 13 (.F 9 7 (.D 10))))) (.F 11 7 (.F 11 10 (.F 12 9 (.F 10 13 (.D 12)))))) (.F 9 7 (.F 9 10 (.F 11 10 (.F 11 12 (.F 11 13 (.D 12))))))) (.F 6 9 (.Y 8 11 [12,13] (.Y 10 12 [13] (.S 12 7 (.S 9 11 (.F 10 13 (.F 12 11 (.D 13))) (.F 9 13 (.F 10 11 (.F 11 13 (.D 12))))) (.F 12 11 (.F 12 13 (.F 10 7 (.F 11 9 (.D 13)))))) (.F 10 7 (.F 10 11 (.F 12 9 (.F 12 11 (.F 12 13 (.D 13))))))) (.F 8 10 (.Y 10 11 [12,13] (.Y 11 12 [13] (.S 11 7 (.F 12 9 (.F 12 13 (.D 13))) (.F 11 13 (.F 12 7 (.F 12 9 (.D 13))))) (.D 11)) (.D 10))))))) (.F 6 8 (.F 6 9 (.Y 10 11 [12,13] (.Y 10 12 [13] (.Y 13 11 [12] (.F 12 7 (.F 10 9 (.D 11))) (.F 11 7 (.F 11 9 (.F 10 13 (.D 12))))) (.F 10 7 (.F 10 9 (.F 11 12 (.F 11 13 (.D 12)))))) (.D 10)))))))
theorem ok_c14_ch : G5.checkTree false false 14 (G5.edgesA (G5.c5Base ++ [(5,7)])) (G5.edgesD (G5.c5Base ++ [(5,7)])) 0 tree_c14_ch = true := by decide +kernel

def tree_c16_nc : G5.CTree := (.Y 5 10 [11,12,13,14,15] (.Y 5 11 [12,13,14,15] (.Y 6 12 [13,14,15] (.Y 6 13 [14,15] (.Y 7 10 [11] (.Y 7 12 [13] (.Y 10 14 [15] (.S 14 8 (.S 14 9 (.S 13 8 (.S 13 11 (.F 15 9 (.F 11 15 (.F 12 15 (.L 11004218027173693185 14514916759421616420)))) (.F 13 15 (.F 15 9 (.F 11 12 (.F 11 15 (.L 13287858944386605825 15705837385867624740)))))) (.S 13 9 (.S 13 11 (.F 15 8 (.F 11 15 (.F 12 15 (.L 13301088884065781505 14514916759421616420)))) (.F 13 15 (.F 15 8 (.F 11 12 (.F 11 15 (.L 13287858944386605825 15705837385867624740)))))) (.F 13 11 (.F 13 15 (.F 15 8 (.F 11 9 (.D 12))))))) (.S 14 13 (.S 8 11 (.S 13 9 (.F 15 9 (.F 15 11 (.F 12 15 (.L 13287858944386605825 11377878212684054820)))) (.F 13 15 (.F 15 9 (.F 15 11 (.F 9 12 (.L 13287858944386605825 11377878212684054820)))))) (.S 8 12 (.F 15 9 (.F 15 11 (.F 9 13 (.D 11)))) (.F 8 15 (.S 13 9 (.S 9 11 (.F 15 11 (.F 12 15 (.L 13287858944386605825 14600492777854764900))) (.F 9 15 (.F 11 12 (.F 11 15 (.L 13287858944386605825 11377878212684054820))))) (.F 13 11 (.S 9 11 (.F 15 9 (.F 12 15 (.L 10225024652311480065 11125965805663060260))) (.F 9 12 (.F 9 15 (.F 11 15 (.L 13287858944386605825 11377878212684054820)))))))))) (.F 14 15 (.S 8 11 (.S 13 9 (.S 9 11 (.F 12 15 (.D 13)) (.F 9 15 (.F 13 11 (.F 12 15 (.L 17264133397964605185 11125965805663060260))))) (.F 13 11 (.F 9 12 (.F 9 15 (.F 13 15 (.L 11004218027173693185 17251416345563660580)))))) (.S 8 12 (.S 9 11 (.S 9 13 (.F 11 15 (.D 13)) (.F 9 15 (.F 11 13 (.D 13)))) (.F 9 13 (.F 9 15 (.F 11 13 (.D 11))))) (.F 8 13 (.S 13 9 (.S 9 11 (.F 15 11 (.F 12 15 (.L 13287858944386605825 17264082788218339620))) (.F 9 15 (.F 11 12 (.F 11 15 (.L 13287858944386605825 17264082788218339620))))) (.F 13 11 (.S 9 11 (.F 15 9 (.F 12 15 (.L 17259647261674260225 11125965805663060260))) (.F 9 12 (.F 9 15 (.F 11 15 (.L 11004218027173693185 17251416345563660580))))))))))))) (.S 14 9 (.S 14 13 (.S 9 11 (.S 13 8 (.F 15 8 (.F 15 11 (.F 12 15 (.L 10224956003703137025 13359917178374095140)))) (.F 13 15 (.F 15 8 (.F 15 11 (.F 8 12 (.L 10224956003703137025 13359917178374095140)))))) (.S 9 12 (.F 15 8 (.F 15 11 (.F 8 13 (.D 11)))) (.F 9 15 (.S 13 8 (.S 8 11 (.F 15 11 (.F 12 15 (.L 11377928822430320385 14514916759421616420))) (.F 8 15 (.F 11 12 (.F 11 15 (.L 10224956003703137025 13359917178374095140))))) (.F 13 11 (.S 8 11 (.F 15 8 (.F 12 15 (.L 11377928822430320385 14514916759421616420))) (.F 8 12 (.F 8 15 (.F 11 15 (.L 10224956003703137025 13359917178374095140)))))))))) (.F 14 15 (.S 9 11 (.S 13 8 (.S 8 11 (.F 12 15 (.D 13)) (.F 8 15 (.F 13 11 (.F 12 15 (.L 17259647261674260225 14514916759421616420))))) (.F 13 11 (.F 8 12 (.F 8 15 (.F 13 15 (.L 17251203008094750465 15705837385867624740)))))) (.S 9 12 (.S 8 11 (.S 8 13 (.F 11 15 (.D 13)) (.F 8 15 (.F 11 13 (.D 13)))) (.F 8 13 (.F 8 15 (.F 11 13 (.D 11))))) (.F 9 13 (.S 13 8 (.S 8 11 (.F 15 11 (.F 12 15 (.L 17259578613065917185 13359917178374095140))) (.F 8 15 (.F 11 12 (.F 11 15 (.L 17259578613065917185 13359917178374095140))))) (.F 13 11 (.S 8 11 (.F 15 8 (.F 12 15 (.L 17264133397964605185 14514916759421616420))) (.F 8 12 (.F 8 15 (.F 11 15 (.L 13360198689321338625 17264082788218339620)))))))))))) (.F 14 13 (.F 14 15 (.S 13 8 (.F 8 11 (.S 9 11 (.F 15 9 (.F 12 15 (.L 17250903458285429505 11377878212684054820))) (.F 9 12 (.F 9 15 (.F 11 15 (.L 17250903458285429505 11377878212684054820)))))) (.S 8 11 (.S 8 12 (.F 15 9 (.F 9 11 (.D 13))) (.F 8 15 (.S 13 9 (.F 9 11 (.F 12 15 (.L 10224956003703137025 17250921497147506980))) (.F 13 11 (.F 9 12 (.F 9 15 (.L 17250903458285429505 11377878212684054820))))))) (.F 8 12 (.F 8 15 (.S 9 11 (.S 9 13 (.F 11 15 (.L 10224956003703137025 17250921497147506980)) (.F 9 15 (.F 11 13 (.L 10224956003703137025 17250921497147506980)))) (.F 9 13 (.D 9))))))))))) (.S 10 8 (.Y 8 14 [15] (.S 13 9 (.S 9 11 (.S 13 14 (.F 14 15 (.F 15 11 (.F 12 15 (.L 13287858944386605825 17264082788218339620)))) (.F 13 15 (.D 15))) (.S 9 14 (.S 13 11 (.F 11 15 (.F 15 12 (.F 14 15 (.L 13287858944386605825 17264082788218339620)))) (.F 13 15 (.D 15))) (.F 9 15 (.S 13 11 (.F 11 14 (.F 15 12 (.F 14 15 (.L 17264083915647436545 11198171833769689380)))) (.F 13 14 (.F 14 11 (.F 15 11 (.F 12 15 (.L 13287858944386605825 11377878212684054820))))))))) (.S 13 11 (.S 13 14 (.S 11 9 (.F 14 15 (.F 15 9 (.F 12 15 (.L 14442927174042470145 11377878212684054820)))) (.F 11 15 (.F 14 9 (.F 15 9 (.F 12 15 (.L 13287858944386605825 11377878212684054820)))))) (.F 13 15 (.F 15 9 (.F 11 14 (.D 15))))) (.F 13 14 (.F 13 15 (.F 15 9 (.F 14 11 (.D 15))))))) (.F 8 13 (.S 14 9 (.S 14 11 (.S 9 12 (.F 15 11 (.F 14 13 (.D 15))) (.S 9 13 (.F 15 11 (.F 14 12 (.D 15))) (.F 9 15 (.F 15 12 (.F 11 13 (.D 14)))))) (.S 14 12 (.F 14 15 (.F 15 11 (.F 9 13 (.D 11)))) (.F 14 13 (.F 14 15 (.F 15 11 (.F 9 12 (.D 11))))))) (.S 14 11 (.S 14 12 (.F 14 15 (.F 15 9 (.F 9 13 (.D 11)))) (.F 14 13 (.F 14 15 (.F 15 9 (.F 9 12 (.D 11)))))) (.F 14 12 (.D 14)))))) (.S 10 9 (.Y 9 14 [15] (.S 13 8 (.S 8 11 (.S 13 14 (.F 14 15 (.F 15 11 (.F 12 15 (.L 17259578613065917185 13359917178374095140)))) (.F 13 15 (.D 15))) (.S 8 14 (.S 13 11 (.F 11 15 (.F 15 12 (.F 14 15 (.L 17259578613065917185 13359917178374095140)))) (.F 13 15 (.D 15))) (.F 8 15 (.S 13 11 (.F 11 14 (.F 15 12 (.F 14 15 (.L 9923354052180264705 17250855457731412260)))) (.F 13 14 (.F 14 11 (.F 15 11 (.F 12 15 (.L 10224956003703137025 13359917178374095140))))))))) (.S 13 11 (.S 13 14 (.S 11 8 (.F 14 15 (.F 15 8 (.F 12 15 (.L 9923354052180264705 17250855457731412260)))) (.F 11 15 (.F 14 8 (.F 15 8 (.F 12 15 (.L 10224956003703137025 13359917178374095140)))))) (.F 13 15 (.F 15 8 (.F 11 14 (.D 15))))) (.F 13 14 (.F 13 15 (.F 15 8 (.F 14 11 (.D 15))))))) (.F 9 13 (.S 14 8 (.S 14 11 (.S 8 12 (.F 15 11 (.F 14 13 (.D 15))) (.S 8 13 (.F 15 11 (.F 14 12 (.D 15))) (.F 8 15 (.F 15 12 (.F 11 13 (.D 14)))))) (.S 14 12 (.F 14 15 (.F 15 11 (.F 8 13 (.D 11)))) (.F 14 13 (.F 14 15 (.F 15 11 (.F 8 12 (.D 11))))))) (.S 14 11 (.S 14 12 (.F 14 15 (.F 15 8 (.F 8 13 (.D 11)))) (.F 14 13 (.F 14 15 (.F 15 8 (.F 8 12 (.D 11)))))) (.F 14 12 (.D 14)))))) (.F 10 13 (.Y 13 14 [15] (.S 8 11 (.S 8 12 (.F 15 9 (.F 15 11 (.F 9 14 (.D 14)))) (.S 8 14 (.S 14 9 (.F 15 9 (.F 15 11 (.F 12 15 (.L 13287858944386605825 11377878212684054820)))) (.F 14 15 (.F 15 9 (.F 15 12 (.F 9 11 (.L 17250903458285429505 11377878212684054820)))))) (.F 8 15 (.S 14 9 (.S 14 11 (.F 15 9 (.F 12 15 (.L 10045249624788771585 11377878212684054820))) (.F 14 15 (.F 15 12 (.F 9 11 (.L 10224956003703137025 17250921497147506980))))) (.F 14 11 (.F 9 12 (.F 9 15 (.D 14)))))))) (.S 8 12 (.S 8 14 (.F 15 9 (.F 15 11 (.F 9 14 (.D 11)))) (.F 8 15 (.S 9 11 (.S 9 14 (.F 11 15 (.D 14)) (.F 9 15 (.F 11 14 (.D 14)))) (.F 9 14 (.F 9 15 (.F 11 14 (.D 11))))))) (.F 8 14 (.F 8 15 (.S 14 9 (.F 15 11 (.F 15 12 (.F 9 11 (.L 10224956003703137025 13359917178374095140)))) (.F 14 11 (.F 15 9 (.F 15 12 (.F 9 11 (.L 10045249624788771585 11377878212684054820)))))))))) (.S 13 8 (.Y 8 14 [15] (.S 15 9 (.S 15 11 (.S 9 12 (.F 11 14 (.D 14)) (.F 9 14 (.F 11 12 (.D 14)))) (.F 15 12 (.F 11 9 (.F 11 14 (.D 14))))) (.F 15 11 (.F 15 12 (.F 9 11 (.F 9 14 (.D 14)))))) (.F 8 11 (.Y 9 14 [15] (.S 14 11 (.F 15 9 (.F 14 12 (.D 15))) (.F 14 12 (.F 14 15 (.F 9 11 (.D 15))))) (.F 9 11 (.F 9 12 (.D 14)))))) (.F 13 9 (.Y 8 14 [15] (.S 8 11 (.S 14 9 (.F 15 11 (.F 14 12 (.D 15))) (.F 14 12 (.F 14 15 (.F 11 9 (.D 15))))) (.S 8 12 (.F 15 9 (.F 11 14 (.F 11 15 (.D 14)))) (.F 8 15 (.Y 9 14 [15] (.F 15 11 (.F 11 12 (.D 14))) (.F 9 11 (.F 14 11 (.F 14 12 (.D 15)))))))) (.F 8 11 (.F 8 12 (.F 14 9 (.F 14 11 (.F 14 15 (.D 15)))))))))))))) (.Y 7 14 [15] (.Y 10 12 [13] (.S 12 8 (.S 8 11 (.S 15 9 (.S 15 11 (.S 9 13 (.F 13 14 (.D 14)) (.F 9 14 (.F 13 14 (.D 13)))) (.F 15 13 (.F 15 14 (.F 9 11 (.D 13))))) (.F 15 11 (.F 9 13 (.F 9 14 (.F 13 15 (.D 14)))))) (.S 8 14 (.S 15 9 (.S 15 11 (.S 9 13 (.F 11 14 (.D 13)) (.F 9 14 (.F 11 13 (.D 13)))) (.F 15 13 (.F 15 14 (.F 9 11 (.D 11))))) (.F 15 11 (.F 15 13 (.F 15 14 (.F 9 11 (.D 9)))))) (.F 8 15 (.S 9 11 (.S 9 13 (.S 11 14 (.F 13 15 (.F 14 15 (.L 17251134359486407425 15561790162426954020))) (.F 11 15 (.F 13 14 (.F 14 15 (.L 13216082817272324865 17264082788218339620))))) (.S 9 14 (.S 11 13 (.F 13 15 (.F 14 15 (.L 17251134359486407425 15561790162426954020))) (.F 11 15 (.F 13 14 (.F 13 15 (.L 13216082817272324865 15705837385867624740))))) (.F 9 15 (.S 11 13 (.F 13 14 (.F 14 15 (.L 17251134359486407425 10932160389112168740))) (.F 11 14 (.F 13 14 (.F 13 15 (.L 10225024652311480065 10910635249993023780)))))))) (.S 9 13 (.S 9 14 (.S 11 13 (.F 11 15 (.F 14 15 (.L 13216082817272324865 17264082788218339620))) (.F 11 14 (.F 11 15 (.F 13 15 (.L 13216082817272324865 15705837385867624740))))) (.F 9 15 (.S 11 13 (.F 11 14 (.F 14 15 (.L 17251134359486407425 10932160389112168740))) (.F 11 14 (.F 11 15 (.F 13 14 (.L 13216082817272324865 11377878212684054820))))))) (.F 9 14 (.F 9 15 (.S 11 13 (.S 11 14 (.F 13 15 (.L 9923354052180264705 10910635249993023780)) (.F 11 15 (.F 13 14 (.L 13216082817272324865 11377878212684054820)))) (.F 11 14 (.D 11)))))))))) (.S 12 9 (.S 9 11 (.S 15 8 (.S 15 11 (.S 8 13 (.F 13 14 (.D 14)) (.F 8 14 (.F 13 14 (.D 13)))) (.F 15 13 (.F 15 14 (.F 8 11 (.D 13))))) (.F 15 11 (.F 8 13 (.F 8 14 (.F 13 15 (.D 14)))))) (.S 9 14 (.S 15 8 (.S 15 11 (.S 8 13 (.F 11 14 (.D 13)) (.F 8 14 (.F 11 13 (.D 13)))) (.F 15 13 (.F 15 14 (.F 8 11 (.D 11))))) (.F 15 11 (.F 15 13 (.F 15 14 (.F 8 11 (.D 8)))))) (.F 9 15 (.S 8 11 (.S 8 13 (.S 11 14 (.F 13 15 (.F 14 15 (.L 15561772123564876545 17251416345563660580))) (.F 11 15 (.F 13 14 (.F 14 15 (.L 13224527070851834625 17251416345563660580))))) (.S 8 14 (.S 11 13 (.F 13 15 (.F 14 15 (.L 15561772123564876545 17251416345563660580))) (.F 11 15 (.F 13 14 (.F 13 15 (.L 15633779151880135425 13216364803349578020))))) (.F 8 15 (.S 11 13 (.F 13 14 (.F 14 15 (.L 9779238180131250945 17251416345563660580))) (.F 11 14 (.F 13 14 (.F 13 15 (.L 10045813121813268225 11377878212684054820)))))))) (.S 8 13 (.S 8 14 (.S 11 13 (.F 11 15 (.F 14 15 (.L 13224527070851834625 17251416345563660580))) (.F 11 14 (.F 11 15 (.F 13 15 (.L 15633779151880135425 13216364803349578020))))) (.F 8 15 (.S 11 13 (.F 11 14 (.F 14 15 (.L 9779238180131250945 17251416345563660580))) (.F 11 14 (.F 11 15 (.F 13 14 (.L 10224956003703137025 13216364803349578020))))))) (.F 8 14 (.F 8 15 (.S 11 13 (.S 11 14 (.F 13 15 (.L 9757713041012105985 15850952989752723300)) (.F 11 15 (.F 13 14 (.L 10224956003703137025 13216364803349578020)))) (.F 11 14 (.D 11)))))))))) (.F 12 15 (.S 8 11 (.S 8 13 (.S 13 9 (.S 9 14 (.F 15 11 (.F 14 15 (.L 13224527070851834625 14514916759421616420))) (.F 9 15 (.F 14 11 (.F 14 15 (.L 14370851497118868225 17264082788218339620))))) (.F 13 14 (.S 9 11 (.F 15 9 (.F 14 15 (.L 14370851497118868225 11377878212684054820))) (.F 9 14 (.F 9 15 (.F 11 15 (.L 13224527070851834625 14514916759421616420))))))) (.S 8 14 (.S 13 9 (.S 13 11 (.F 15 9 (.F 14 15 (.L 14370851497118868225 17264082788218339620))) (.F 13 14 (.F 15 9 (.F 11 15 (.L 14370851497118868225 11377878212684054820))))) (.F 13 11 (.F 9 14 (.F 9 15 (.D 13))))) (.F 8 15 (.S 13 9 (.S 13 11 (.F 14 9 (.F 14 15 (.L 9779238180131250945 14514916759421616420))) (.F 13 14 (.S 9 11 (.F 14 15 (.L 14370851497118868225 17264082788218339620)) (.F 9 15 (.F 11 14 (.L 14370851497118868225 11377878212684054820)))))) (.F 13 11 (.F 9 14 (.F 9 15 (.F 13 14 (.L 9779238180131250945 14514916759421616420))))))))) (.S 8 13 (.S 8 14 (.S 13 9 (.S 9 11 (.F 15 11 (.F 14 15 (.L 17259578613065917185 14370869535980945700))) (.F 9 15 (.F 11 14 (.F 11 15 (.L 14442858525434127105 13229031246004257060))))) (.F 13 11 (.S 9 11 (.F 15 9 (.F 14 15 (.L 17259578613065917185 14370869535980945700))) (.F 9 14 (.F 9 15 (.F 11 15 (.L 13224527070851834625 14514916759421616420))))))) (.F 8 15 (.S 13 9 (.S 9 11 (.F 14 11 (.F 14 15 (.L 17259578613065917185 14370869535980945700))) (.F 9 14 (.F 11 14 (.F 11 15 (.L 13224527070851834625 14514916759421616420))))) (.S 9 11 (.S 9 14 (.S 11 13 (.F 14 15 (.L 9779238180131250945 14514916759421616420)) (.F 11 15 (.F 13 14 (.L 13224527070851834625 14514916759421616420)))) (.F 9 15 (.F 14 11 (.F 13 14 (.L 10224956003703137025 14370869535980945700))))) (.F 9 14 (.F 9 15 (.F 11 13 (.F 11 14 (.L 9779238180131250945 14514916759421616420))))))))) (.F 8 14 (.F 8 15 (.S 13 9 (.S 13 11 (.S 9 14 (.F 11 15 (.L 9779238180131250945 14514916759421616420)) (.F 9 15 (.F 11 14 (.L 14442858525434127105 10932160389112168740)))) (.F 13 14 (.F 11 9 (.F 11 15 (.L 10224956003703137025 14370869535980945700))))) (.F 13 11 (.F 13 14 (.F 9 11 (.F 9 15 (.L 10224956003703137025 14370869535980945700))))))))))))) (.S 10 8 (.Y 8 12 [13] (.S 13 9 (.S 9 11 (.S 13 14 (.F 14 15 (.F 15 11 (.F 12 15 (.L 13216082817272324865 17264082788218339620)))) (.F 13 15 (.D 15))) (.S 9 14 (.S 13 11 (.F 11 15 (.F 15 12 (.F 14 15 (.L 13216082817272324865 17264082788218339620)))) (.F 13 15 (.D 15))) (.F 9 15 (.S 13 11 (.F 11 14 (.F 15 12 (.F 14 15 (.L 17251134359486407425 10932160389112168740)))) (.F 13 14 (.F 14 11 (.F 15 11 (.F 12 15 (.L 13216082817272324865 11377878212684054820))))))))) (.S 13 11 (.S 13 14 (.S 11 9 (.F 14 15 (.F 15 9 (.F 12 15 (.L 17251134359486407425 10932160389112168740)))) (.F 11 15 (.F 14 9 (.F 15 9 (.F 12 15 (.L 13216082817272324865 11377878212684054820)))))) (.F 13 15 (.F 15 9 (.F 11 14 (.D 15))))) (.F 13 14 (.F 13 15 (.F 15 9 (.F 14 11 (.D 15))))))) (.F 8 15 (.S 12 9 (.S 13 11 (.S 12 14 (.F 13 15 (.S 9 11 (.F 14 15 (.L 9779238180131250945 17251416345563660580)) (.F 9 15 (.F 11 14 (.L 9779238180131250945 11272043621457625380))))) (.F 12 15 (.F 13 14 (.S 9 11 (.F 14 15 (.L 9779238180131250945 17251416345563660580)) (.F 9 14 (.F 11 15 (.L 9779238180131250945 14514916759421616420))))))) (.F 13 14 (.F 13 15 (.F 12 11 (.S 9 14 (.F 11 15 (.L 9758109964708684545 15705837385867624740)) (.F 9 15 (.F 11 14 (.L 9758109964708684545 11377878212684054820)))))))) (.S 12 11 (.S 12 14 (.F 13 9 (.F 13 15 (.S 9 11 (.F 14 15 (.L 9758109964708684545 17264082788218339620)) (.F 9 14 (.F 11 15 (.L 9758109964708684545 15705837385867624740)))))) (.F 12 15 (.F 13 9 (.F 13 14 (.S 9 11 (.F 14 15 (.L 9758109964708684545 17264082788218339620)) (.F 9 15 (.F 11 14 (.L 9758109964708684545 11377878212684054820)))))))) (.F 12 14 (.F 12 15 (.F 13 9 (.F 13 11 (.S 9 14 (.F 11 15 (.L 9779238180131250945 14514916759421616420)) (.F 9 15 (.F 11 14 (.L 9779238180131250945 11272043621457625380)))))))))))) (.S 10 9 (.Y 9 12 [13] (.S 13 8 (.S 8 11 (.S 13 14 (.F 14 15 (.F 15 11 (.F 12 15 (.L 13224527070851834625 17251416345563660580)))) (.F 13 15 (.D 15))) (.S 8 14 (.S 13 11 (.F 11 15 (.F 15 12 (.F 14 15 (.L 13224527070851834625 17251416345563660580)))) (.F 13 15 (.D 15))) (.F 8 15 (.S 13 11 (.F 11 14 (.F 15 12 (.F 14 15 (.L 9779238180131250945 17251416345563660580)))) (.F 13 14 (.F 14 11 (.F 15 11 (.F 12 15 (.L 10224956003703137025 13216364803349578020))))))))) (.S 13 11 (.S 13 14 (.S 11 8 (.F 14 15 (.F 15 8 (.F 12 15 (.L 9779238180131250945 17251416345563660580)))) (.F 11 15 (.F 14 8 (.F 15 8 (.F 12 15 (.L 10224956003703137025 13216364803349578020)))))) (.F 13 15 (.F 15 8 (.F 11 14 (.D 15))))) (.F 13 14 (.F 13 15 (.F 15 8 (.F 14 11 (.D 15))))))) (.F 9 15 (.S 12 8 (.S 13 11 (.S 12 14 (.F 13 15 (.S 8 11 (.F 14 15 (.L 15561772123564876545 11272043621457625380)) (.F 8 15 (.F 11 14 (.L 9779238180131250945 11272043621457625380))))) (.F 12 15 (.F 13 14 (.S 8 11 (.F 14 15 (.L 14370851497118868225 11377878212684054820)) (.F 8 14 (.F 11 15 (.L 13216082817272324865 11377878212684054820))))))) (.F 13 14 (.F 13 15 (.F 12 11 (.S 8 14 (.F 11 15 (.L 13216082817272324865 11377878212684054820)) (.F 8 15 (.F 11 14 (.L 9758109964708684545 11377878212684054820)))))))) (.S 12 11 (.S 12 14 (.F 13 8 (.F 13 15 (.S 8 11 (.F 14 15 (.L 15561772123564876545 11272043621457625380)) (.F 8 14 (.F 11 15 (.L 13224527070851834625 11272043621457625380)))))) (.F 12 15 (.F 13 8 (.F 13 14 (.S 8 11 (.F 14 15 (.L 14370851497118868225 11377878212684054820)) (.F 8 15 (.F 11 14 (.L 9758109964708684545 11377878212684054820)))))))) (.F 12 14 (.F 12 15 (.F 13 8 (.F 13 11 (.S 8 14 (.F 11 15 (.L 13224527070851834625 11272043621457625380)) (.F 8 15 (.F 11 14 (.L 9779238180131250945 11272043621457625380)))))))))))) (.F 10 15 (.Y 15 12 [13] (.S 15 8 (.S 8 11 (.S 12 9 (.F 13 11 (.F 9 14 (.F 13 14 (.L 9779238180131250945 14514916759421616420)))) (.F 12 14 (.F 13 9 (.F 13 11 (.F 9 14 (.L 9779238180131250945 14514916759421616420)))))) (.S 8 13 (.S 12 9 (.S 9 11 (.F 14 11 (.F 13 14 (.L 10224956003703137025 14370869535980945700))) (.F 9 14 (.F 11 13 (.F 11 14 (.L 9779238180131250945 14514916759421616420))))) (.S 9 11 (.S 9 13 (.F 14 11 (.F 12 14 (.L 10119190061085050625 12075944814654292260))) (.F 9 14 (.S 11 12 (.F 13 14 (.L 10224956003703137025 14370869535980945700)) (.F 11 13 (.F 12 14 (.L 9779238180131250945 14514916759421616420)))))) (.F 9 13 (.F 9 14 (.F 11 12 (.F 11 14 (.L 10058479564467947265 14514916759421616420))))))) (.F 8 14 (.S 12 9 (.F 13 11 (.F 13 14 (.F 9 11 (.L 10224956003703137025 14370869535980945700)))) (.F 12 11 (.F 13 9 (.F 13 14 (.F 9 11 (.L 10224956003703137025 14370869535980945700))))))))) (.F 15 9 (.S 9 11 (.S 12 8 (.F 13 11 (.F 8 14 (.F 13 14 (.L 14442858525434127105 10932160389112168740)))) (.F 12 14 (.F 13 8 (.F 13 11 (.F 8 14 (.L 14442858525434127105 10932160389112168740)))))) (.S 9 13 (.S 12 8 (.S 8 11 (.F 14 11 (.F 13 14 (.L 14370851497118868225 11377878212684054820))) (.F 8 14 (.F 11 13 (.F 11 14 (.L 14442858525434127105 10932160389112168740))))) (.S 8 11 (.S 8 13 (.F 14 11 (.F 12 14 (.L 11272094231203890945 12075944814654292260))) (.F 8 14 (.S 11 12 (.F 13 14 (.L 14370851497118868225 11377878212684054820)) (.F 11 13 (.F 12 14 (.L 14442858525434127105 10932160389112168740)))))) (.F 8 13 (.F 8 14 (.F 11 12 (.F 11 14 (.L 10983089811751126785 12075944814654292260))))))) (.F 9 14 (.S 12 8 (.F 13 11 (.F 13 14 (.F 8 11 (.L 14370851497118868225 11377878212684054820)))) (.F 12 11 (.F 13 8 (.F 13 14 (.F 8 11 (.L 14370851497118868225 11377878212684054820))))))))))) (.F 15 8 (.F 15 9 (.S 12 8 (.S 12 11 (.F 13 9 (.F 11 14 (.F 13 14 (.L 9758109964708684545 11377878212684054820)))) (.F 12 14 (.F 13 9 (.F 11 13 (.F 11 14 (.L 9779238180131250945 11272043621457625380)))))) (.S 12 9 (.S 12 11 (.F 13 8 (.F 11 14 (.F 13 14 (.L 9758109964708684545 11377878212684054820)))) (.F 12 14 (.F 13 8 (.F 11 13 (.F 11 14 (.L 9779238180131250945 11272043621457625380)))))) (.F 12 11 (.F 12 14 (.F 13 8 (.F 11 9 (.D 13)))))))))))))) (.D 7))) (.Y 7 12 [13] (.Y 7 14 [15] (.Y 12 10 [11] (.S 10 8 (.S 8 13 (.S 15 9 (.S 15 11 (.S 9 13 (.F 11 14 (.D 14)) (.F 9 14 (.F 11 13 (.D 14)))) (.F 15 13 (.F 11 9 (.F 11 14 (.D 14))))) (.F 15 11 (.F 15 13 (.F 9 11 (.F 9 14 (.D 14)))))) (.S 8 14 (.S 15 9 (.S 15 11 (.S 9 13 (.F 11 14 (.D 13)) (.F 9 14 (.F 11 13 (.D 13)))) (.F 15 13 (.F 15 14 (.F 9 11 (.D 11))))) (.F 15 11 (.F 15 13 (.F 15 14 (.F 9 11 (.D 9)))))) (.F 8 15 (.S 9 11 (.S 9 13 (.S 11 14 (.F 13 15 (.F 14 15 (.L 15561722641247707905 17250921497147506980))) (.F 11 15 (.F 13 14 (.F 14 15 (.L 17250853975968260865 13229031246004257060))))) (.S 9 14 (.S 11 13 (.F 13 15 (.F 14 15 (.L 15561722641247707905 17250921497147506980))) (.F 11 15 (.F 13 14 (.F 13 15 (.L 15561722641247707905 13359917178374095140))))) (.F 9 15 (.S 11 13 (.F 13 14 (.F 14 15 (.L 17250853975968260865 10932160389112168740))) (.F 11 14 (.F 13 14 (.F 13 15 (.L 15561722641247707905 11198171833769689380)))))))) (.S 9 13 (.S 9 14 (.S 11 13 (.F 11 15 (.F 14 15 (.L 17250853975968260865 13229031246004257060))) (.F 11 14 (.F 11 15 (.F 13 15 (.L 15561722641247707905 13359917178374095140))))) (.F 9 15 (.S 11 13 (.F 11 14 (.F 14 15 (.L 17250853975968260865 10932160389112168740))) (.F 11 14 (.F 11 15 (.F 13 14 (.L 10058479564467947265 10910635249993023780))))))) (.F 9 14 (.F 9 15 (.S 11 13 (.S 11 14 (.F 13 15 (.L 15561722641247707905 11198171833769689380)) (.F 11 15 (.F 13 14 (.L 9923354052180264705 10910635249993023780)))) (.F 11 14 (.D 11)))))))))) (.S 10 9 (.S 9 13 (.S 15 8 (.S 15 11 (.S 8 13 (.F 11 14 (.D 14)) (.F 8 14 (.F 11 13 (.D 14)))) (.F 15 13 (.F 11 8 (.F 11 14 (.D 14))))) (.F 15 11 (.F 15 13 (.F 8 11 (.F 8 14 (.D 14)))))) (.S 9 14 (.S 15 8 (.S 15 11 (.S 8 13 (.F 11 14 (.D 13)) (.F 8 14 (.F 11 13 (.D 13)))) (.F 15 13 (.F 15 14 (.F 8 11 (.D 11))))) (.F 15 11 (.F 15 13 (.F 15 14 (.F 8 11 (.D 8)))))) (.F 9 15 (.S 8 11 (.S 8 13 (.S 11 14 (.F 13 15 (.F 14 15 (.L 15561772123564876545 17250855457731412260))) (.F 11 15 (.F 13 14 (.F 14 15 (.L 13224527070851834625 17250855457731412260))))) (.S 8 14 (.S 11 13 (.F 13 15 (.F 14 15 (.L 15561772123564876545 17250855457731412260))) (.F 11 15 (.F 13 14 (.F 13 15 (.L 13287858944386605825 15561724123010859300))))) (.F 8 15 (.S 11 13 (.F 13 14 (.F 14 15 (.L 9779238180131250945 17250855457731412260))) (.F 11 14 (.F 13 14 (.F 13 15 (.L 10045249624788771585 15561724123010859300)))))))) (.S 8 13 (.S 8 14 (.S 11 13 (.F 11 15 (.F 14 15 (.L 13224527070851834625 17250855457731412260))) (.F 11 14 (.F 11 15 (.F 13 15 (.L 13287858944386605825 15561724123010859300))))) (.F 8 15 (.S 11 13 (.F 11 14 (.F 14 15 (.L 9779238180131250945 17250855457731412260))) (.F 11 14 (.F 11 15 (.F 13 14 (.L 10224958612895385345 11198171833769689380))))))) (.F 8 14 (.F 8 15 (.S 11 13 (.S 11 14 (.F 13 15 (.L 10045249624788771585 15561724123010859300)) (.F 11 15 (.F 13 14 (.L 9779238180131250945 11379009607817004900)))) (.F 11 14 (.D 11)))))))))) (.F 10 15 (.S 8 11 (.S 8 13 (.S 11 9 (.S 9 14 (.F 15 13 (.F 14 15 (.L 15561772123564876545 12206830747024130340))) (.F 9 15 (.F 14 13 (.F 14 15 (.L 12071440639501869825 17250921497147506980))))) (.F 11 14 (.S 9 13 (.F 15 9 (.F 14 15 (.L 17250903458285429505 12075944814654292260))) (.F 9 14 (.F 9 15 (.F 13 15 (.L 15561772123564876545 12206830747024130340))))))) (.S 8 14 (.S 11 9 (.S 9 13 (.F 15 13 (.F 14 15 (.L 17250903458285429505 12075944814654292260))) (.F 9 15 (.F 13 14 (.F 13 15 (.L 12134772513036641025 15561790162426954020))))) (.F 11 13 (.S 9 13 (.F 15 9 (.F 14 15 (.L 17250903458285429505 12075944814654292260))) (.F 9 14 (.F 9 15 (.F 13 15 (.L 15561772123564876545 12206830747024130340))))))) (.F 8 15 (.S 11 9 (.S 9 13 (.F 14 13 (.F 14 15 (.L 17250903458285429505 12075944814654292260))) (.F 9 14 (.F 13 14 (.F 13 15 (.L 15561772123564876545 12206830747024130340))))) (.S 9 13 (.S 9 14 (.S 11 13 (.F 14 15 (.L 9779238180131250945 12206830747024130340)) (.F 11 14 (.F 13 15 (.L 15561772123564876545 12206830747024130340)))) (.F 9 15 (.F 14 11 (.F 13 14 (.L 10045249624788771585 12075944814654292260))))) (.F 9 14 (.F 9 15 (.F 13 11 (.F 13 14 (.L 9779238180131250945 12206830747024130340)))))))))) (.S 8 13 (.S 8 14 (.S 11 9 (.S 11 13 (.F 15 9 (.F 14 15 (.L 12071440639501869825 17250921497147506980))) (.F 11 14 (.F 15 9 (.F 13 15 (.L 12071440639501869825 11198171833769689380))))) (.F 11 13 (.F 9 14 (.F 9 15 (.D 11))))) (.F 8 15 (.S 11 9 (.S 11 13 (.F 14 9 (.F 14 15 (.L 9779238180131250945 12206830747024130340))) (.F 11 14 (.S 9 13 (.F 14 15 (.L 10045249624788771585 12075944814654292260)) (.F 9 15 (.F 13 14 (.L 12071440639501869825 11198171833769689380)))))) (.F 11 13 (.F 9 14 (.F 9 15 (.F 11 14 (.L 9779238180131250945 12206830747024130340)))))))) (.F 8 14 (.F 8 15 (.S 11 9 (.S 11 13 (.S 9 14 (.F 13 15 (.L 9779238180131250945 12206830747024130340)) (.F 9 15 (.F 13 14 (.L 12134772513036641025 10932160389112168740)))) (.F 11 14 (.F 13 9 (.F 13 15 (.L 10045249624788771585 12075944814654292260))))) (.F 11 13 (.F 11 14 (.F 9 13 (.F 9 15 (.L 10045249624788771585 12075944814654292260))))))))))))) (.S 12 8 (.Y 8 10 [11] (.S 11 9 (.S 9 13 (.S 11 14 (.F 14 15 (.F 15 10 (.F 13 15 (.L 15561722641247707905 17250921497147506980)))) (.F 11 15 (.D 15))) (.S 9 14 (.S 11 13 (.F 13 15 (.F 15 10 (.F 14 15 (.L 15561722641247707905 17250921497147506980)))) (.F 11 15 (.D 15))) (.F 9 15 (.S 11 13 (.F 13 14 (.F 15 10 (.F 14 15 (.L 17250853975968260865 10932160389112168740)))) (.F 11 14 (.F 14 13 (.F 15 10 (.F 13 15 (.L 15561722641247707905 11198171833769689380))))))))) (.S 11 13 (.S 11 14 (.S 10 9 (.F 15 9 (.F 13 15 (.D 14))) (.F 10 15 (.S 9 13 (.F 9 15 (.F 14 15 (.L 17250853975968260865 10932160389112168740))) (.F 9 14 (.F 9 15 (.F 13 15 (.L 15561722641247707905 11198171833769689380))))))) (.F 11 15 (.F 15 9 (.F 13 14 (.D 15))))) (.F 11 14 (.F 11 15 (.F 15 9 (.F 14 13 (.D 15))))))) (.F 8 15 (.S 10 9 (.S 11 13 (.S 10 14 (.F 11 15 (.S 9 13 (.F 14 15 (.L 9779238180131250945 17250855457731412260)) (.F 9 15 (.F 13 14 (.L 9779238180131250945 11125965805663060260))))) (.F 10 15 (.F 11 14 (.S 9 13 (.F 14 15 (.L 9779238180131250945 17250855457731412260)) (.F 9 14 (.F 13 15 (.L 9779238180131250945 12206830747024130340))))))) (.F 11 14 (.F 11 15 (.F 10 13 (.S 9 14 (.F 13 15 (.L 10045249624788771585 15561724123010859300)) (.F 9 15 (.F 13 14 (.L 10045249624788771585 10927524848090513700)))))))) (.S 10 13 (.S 10 14 (.F 11 9 (.F 11 15 (.S 9 13 (.F 14 15 (.L 9774602639109595905 17250921497147506980)) (.F 9 14 (.F 13 15 (.L 9774602639109595905 13359917178374095140)))))) (.F 10 15 (.F 11 9 (.F 11 14 (.S 9 13 (.F 14 15 (.L 10045249624788771585 12075944814654292260)) (.F 9 15 (.F 13 14 (.L 10045249624788771585 10927524848090513700)))))))) (.F 10 14 (.F 10 15 (.F 11 9 (.F 11 13 (.S 9 14 (.F 13 15 (.L 9779238180131250945 12206830747024130340)) (.F 9 15 (.F 13 14 (.L 9779238180131250945 11125965805663060260)))))))))))) (.S 12 9 (.Y 9 10 [11] (.S 11 8 (.S 8 13 (.S 11 14 (.F 14 15 (.F 15 10 (.F 13 15 (.L 15561772123564876545 17250855457731412260)))) (.F 11 15 (.D 15))) (.S 8 14 (.S 11 13 (.F 13 15 (.F 15 10 (.F 14 15 (.L 15561772123564876545 17250855457731412260)))) (.F 11 15 (.D 15))) (.F 8 15 (.S 11 13 (.F 13 14 (.F 15 10 (.F 14 15 (.L 9779238180131250945 17250855457731412260)))) (.F 11 14 (.F 14 13 (.F 15 10 (.F 13 15 (.L 10045249624788771585 15561724123010859300))))))))) (.S 11 13 (.S 11 14 (.S 10 8 (.F 15 8 (.F 13 15 (.D 14))) (.F 10 15 (.S 8 13 (.F 8 15 (.F 14 15 (.L 9779238180131250945 17250855457731412260))) (.F 8 14 (.F 8 15 (.F 13 15 (.L 10045249624788771585 15561724123010859300))))))) (.F 11 15 (.F 15 8 (.F 13 14 (.D 15))))) (.F 11 14 (.F 11 15 (.F 15 8 (.F 14 13 (.D 15))))))) (.F 9 15 (.S 10 8 (.S 11 13 (.S 10 14 (.F 11 15 (.S 8 13 (.F 14 15 (.L 13224527070851834625 11125965805663060260)) (.F 8 15 (.F 13 14 (.L 9779238180131250945 11125965805663060260))))) (.F 10 15 (.F 11 14 (.S 8 13 (.F 14 15 (.L 12071440639501869825 11198171833769689380)) (.F 8 14 (.F 13 15 (.L 15561722641247707905 11198171833769689380))))))) (.F 11 14 (.F 11 15 (.F 10 13 (.S 8 14 (.F 13 15 (.L 13287858944386605825 10927524848090513700)) (.F 8 15 (.F 13 14 (.L 10045249624788771585 10927524848090513700)))))))) (.S 10 13 (.S 10 14 (.F 11 8 (.F 11 15 (.S 8 13 (.F 14 15 (.L 13224527070851834625 11125965805663060260)) (.F 8 14 (.F 13 15 (.L 15561772123564876545 11125965805663060260)))))) (.F 10 15 (.F 11 8 (.F 11 14 (.S 8 13 (.F 14 15 (.L 17250903458285429505 10927524848090513700)) (.F 8 15 (.F 13 14 (.L 10045249624788771585 10927524848090513700)))))))) (.F 10 14 (.F 10 15 (.F 11 8 (.F 11 13 (.S 8 14 (.F 13 15 (.L 15561772123564876545 11125965805663060260)) (.F 8 15 (.F 13 14 (.L 9779238180131250945 11125965805663060260)))))))))))) (.F 12 15 (.Y 15 10 [11] (.S 15 8 (.S 8 11 (.S 10 9 (.S 9 13 (.F 14 11 (.F 13 14 (.L 10045249624788771585 12075944814654292260))) (.F 9 14 (.F 13 11 (.F 13 14 (.L 9779238180131250945 12206830747024130340))))) (.S 9 11 (.S 9 13 (.F 14 10 (.F 13 14 (.L 9986273536361318145 14370869535980945700))) (.F 9 14 (.F 13 10 (.F 13 14 (.L 10225024652311480065 12206830747024130340))))) (.F 9 13 (.F 9 14 (.S 10 13 (.F 11 14 (.L 10045249624788771585 12075944814654292260)) (.F 10 14 (.F 11 13 (.L 9779238180131250945 12206830747024130340)))))))) (.S 8 13 (.S 10 9 (.F 11 13 (.F 9 14 (.F 11 14 (.L 9779238180131250945 12206830747024130340)))) (.F 10 14 (.F 11 9 (.F 11 13 (.F 9 14 (.L 9779238180131250945 12206830747024130340)))))) (.F 8 14 (.S 10 9 (.F 11 13 (.F 11 14 (.F 9 13 (.L 10045249624788771585 12075944814654292260)))) (.F 10 13 (.F 11 9 (.F 11 14 (.F 9 13 (.L 10045249624788771585 12075944814654292260))))))))) (.F 15 9 (.S 9 11 (.S 10 8 (.S 8 13 (.F 14 11 (.F 13 14 (.L 12071440639501869825 11198171833769689380))) (.F 8 14 (.F 13 11 (.F 13 14 (.L 12134772513036641025 10932160389112168740))))) (.S 8 11 (.S 8 13 (.F 14 10 (.F 13 14 (.L 11134691570189813505 14370869535980945700))) (.F 8 14 (.F 13 10 (.F 13 14 (.L 14442927174042470145 10927524848090513700))))) (.F 8 13 (.F 8 14 (.S 10 13 (.F 11 14 (.L 12071440639501869825 11198171833769689380)) (.F 10 14 (.F 11 13 (.L 12134772513036641025 10932160389112168740)))))))) (.S 9 13 (.S 10 8 (.F 11 13 (.F 8 14 (.F 11 14 (.L 12134772513036641025 10932160389112168740)))) (.F 10 14 (.F 11 8 (.F 11 13 (.F 8 14 (.L 12134772513036641025 10932160389112168740)))))) (.F 9 14 (.S 10 8 (.F 11 13 (.F 11 14 (.F 8 13 (.L 12071440639501869825 11198171833769689380)))) (.F 10 13 (.F 11 8 (.F 11 14 (.F 8 13 (.L 12071440639501869825 11198171833769689380))))))))))) (.F 15 8 (.F 15 9 (.S 10 8 (.S 10 13 (.F 11 9 (.F 11 14 (.F 13 14 (.L 10045249624788771585 10927524848090513700)))) (.F 10 14 (.F 11 9 (.F 11 13 (.F 13 14 (.L 9779238180131250945 11125965805663060260)))))) (.S 10 9 (.S 10 13 (.F 11 8 (.F 11 14 (.F 13 14 (.L 10045249624788771585 10927524848090513700)))) (.F 10 14 (.F 11 8 (.F 11 13 (.F 13 14 (.L 9779238180131250945 11125965805663060260)))))) (.F 10 13 (.F 10 14 (.F 11 8 (.D 11))))))))))))) (.D 7)) (.F 7 14 (.F 7 15 (.Y 8 10 [11] (.Y 8 12 [13] (.Y 10 14 [15] (.S 14 9 (.S 13 9 (.S 11 12 (.F 11 15 (.F 13 15 (.L 13216082817272324865 8833351983704342820))) (.F 11 13 (.F 11 15 (.F 12 15 (.L 13216082817272324865 8833351983704342820))))) (.F 13 11 (.F 13 15 (.F 11 9 (.D 12))))) (.F 14 13 (.S 13 9 (.S 9 11 (.F 15 11 (.F 12 15 (.L 13216082817272324865 8833351983704342820))) (.F 9 15 (.F 11 12 (.F 11 15 (.L 13216082817272324865 8833351983704342820))))) (.F 13 11 (.S 9 11 (.F 15 9 (.F 12 15 (.L 9072035578475258625 14370869535980945700))) (.F 9 12 (.F 9 15 (.F 11 15 (.L 9072035578475258625 13216364803349578020))))))))) (.S 10 9 (.Y 9 14 [15] (.S 13 11 (.S 11 14 (.F 12 15 (.D 13)) (.F 11 15 (.F 13 14 (.F 12 15 (.L 13216082817272324865 9072037060238410020))))) (.F 13 14 (.F 11 12 (.F 11 15 (.D 13))))) (.F 9 13 (.Y 11 14 [15] (.F 15 12 (.F 11 13 (.D 14))) (.F 11 12 (.D 11))))) (.F 10 13 (.Y 11 14 [15] (.S 11 9 (.S 14 12 (.F 15 9 (.F 13 15 (.L 8892609583079039745 10927524848090513700))) (.F 14 13 (.F 15 9 (.F 12 15 (.L 8892609583079039745 10927524848090513700))))) (.F 11 12 (.F 15 9 (.F 9 13 (.D 14))))) (.F 11 9 (.F 11 12 (.F 14 9 (.F 14 13 (.D 15))))))))) (.Y 8 14 [15] (.Y 10 12 [13] (.S 12 9 (.S 13 11 (.S 13 14 (.F 15 9 (.F 11 15 (.L 8698374265535800065 10910635249993023780))) (.F 13 15 (.F 15 9 (.F 11 14 (.L 8698374265535800065 10910635249993023780))))) (.F 13 14 (.F 11 9 (.F 11 15 (.D 13))))) (.F 12 15 (.S 13 9 (.S 13 11 (.S 9 14 (.F 11 15 (.L 14370802014801699585 8770432499523289380)) (.F 9 15 (.F 11 14 (.L 8698374265535800065 10910635249993023780)))) (.F 13 14 (.F 11 9 (.F 11 15 (.L 9072035578475258625 14370869535980945700))))) (.F 13 11 (.F 13 14 (.F 9 11 (.F 9 15 (.L 8698374265535800065 10910635249993023780)))))))) (.S 10 9 (.Y 9 12 [13] (.S 13 11 (.S 11 14 (.F 12 15 (.D 13)) (.F 11 15 (.F 13 14 (.F 12 15 (.L 8698374265535800065 14370803496564850980))))) (.F 13 14 (.F 11 12 (.F 11 15 (.D 13))))) (.F 9 15 (.Y 11 12 [13] (.F 13 14 (.F 11 15 (.D 12))) (.F 11 14 (.D 11))))) (.F 10 15 (.Y 11 12 [13] (.S 11 9 (.S 12 14 (.F 13 9 (.F 13 15 (.L 8677246050113233665 12075944814654292260))) (.F 12 15 (.F 13 9 (.F 13 14 (.L 8677246050113233665 12075944814654292260))))) (.F 11 14 (.F 13 9 (.F 9 15 (.D 12))))) (.F 11 9 (.F 11 14 (.F 12 9 (.F 12 15 (.D 13))))))))) (.D 8))) (.Y 8 12 [13] (.Y 8 14 [15] (.Y 12 10 [11] (.S 10 9 (.S 11 13 (.S 11 14 (.F 15 9 (.F 13 15 (.L 8698374265535800065 10910635249993023780))) (.F 11 15 (.F 15 9 (.F 13 14 (.L 8698374265535800065 10910635249993023780))))) (.F 11 14 (.D 11))) (.F 10 15 (.S 11 9 (.S 11 13 (.S 9 14 (.F 13 15 (.L 12062996385922360065 8770432499523289380)) (.F 9 15 (.F 13 14 (.L 8698374265535800065 10910635249993023780)))) (.F 11 14 (.F 13 9 (.F 13 15 (.L 8892609583079039745 12075944814654292260))))) (.F 11 13 (.F 11 14 (.F 9 13 (.F 9 15 (.L 8698374265535800065 10910635249993023780)))))))) (.S 12 9 (.Y 9 10 [11] (.S 11 13 (.S 10 14 (.F 11 15 (.D 13)) (.F 10 15 (.F 11 14 (.F 13 15 (.L 8698374265535800065 12063278371999613220))))) (.F 11 14 (.D 11))) (.F 9 15 (.Y 13 10 [11] (.F 11 14 (.F 10 15 (.D 11))) (.F 10 14 (.D 10))))) (.F 12 15 (.Y 13 10 [11] (.S 11 9 (.S 10 14 (.F 11 15 (.F 9 13 (.L 13216082817272324865 8833351983704342820))) (.F 10 15 (.F 11 14 (.F 9 13 (.L 8892609583079039745 12075944814654292260))))) (.F 11 14 (.D 11))) (.F 13 9 (.F 13 14 (.F 10 9 (.F 10 15 (.D 11))))))))) (.D 8)) (.F 8 14 (.D 8)))))))) (.Y 6 10 [11] (.Y 7 13 [14,15] (.Y 7 14 [15] (.Y 10 13 [14] (.S 13 8 (.S 8 11 (.S 15 9 (.S 15 11 (.S 9 12 (.F 12 14 (.D 14)) (.F 9 14 (.F 12 14 (.D 12)))) (.F 15 12 (.F 15 14 (.F 9 11 (.D 12))))) (.F 15 11 (.F 9 12 (.F 9 14 (.F 12 15 (.D 14)))))) (.S 8 12 (.S 15 9 (.S 15 11 (.S 9 12 (.F 11 14 (.D 14)) (.F 9 14 (.F 11 12 (.D 14)))) (.F 15 12 (.F 11 9 (.F 11 14 (.D 14))))) (.F 15 11 (.F 15 12 (.F 9 11 (.F 9 14 (.D 14)))))) (.F 8 15 (.S 9 11 (.S 9 12 (.S 11 14 (.F 12 15 (.F 14 15 (.L 14379807027867755265 17255143622049825060))) (.F 11 15 (.F 12 14 (.F 14 15 (.L 13224527070851834625 17255918846434378020))))) (.S 9 14 (.S 11 12 (.F 12 15 (.F 14 15 (.L 14379807027867755265 17255143622049825060))) (.F 11 15 (.F 12 14 (.F 12 15 (.L 13224527070851834625 14519419260292333860))))) (.F 9 15 (.S 11 12 (.F 12 14 (.F 14 15 (.L 17259647261674260225 11276546122328342820))) (.F 11 14 (.F 12 14 (.F 12 15 (.L 14379807027867755265 11202393958672007460)))))))) (.S 9 12 (.S 9 14 (.S 11 12 (.F 11 15 (.F 14 15 (.L 13224527070851834625 17255918846434378020))) (.F 11 14 (.F 11 15 (.F 12 15 (.L 13224527070851834625 14519419260292333860))))) (.F 9 15 (.S 11 12 (.F 11 14 (.F 14 15 (.L 11206897598296442625 17255918846434378020))) (.F 11 14 (.F 11 15 (.F 12 14 (.L 13224527070851834625 11276546122328342820))))))) (.F 9 14 (.F 9 15 (.S 11 12 (.S 11 14 (.F 12 15 (.L 14379807027867755265 11202393958672007460)) (.F 11 15 (.F 12 14 (.L 13224527070851834625 11276546122328342820)))) (.F 11 14 (.D 11)))))))))) (.S 13 9 (.S 9 11 (.S 15 8 (.S 15 11 (.S 8 12 (.F 12 14 (.D 14)) (.F 8 14 (.F 12 14 (.D 12)))) (.F 15 12 (.F 15 14 (.F 8 11 (.D 12))))) (.F 15 11 (.F 8 12 (.F 8 14 (.F 12 15 (.D 14)))))) (.S 9 12 (.S 15 8 (.S 15 11 (.S 8 12 (.F 11 14 (.D 14)) (.F 8 14 (.F 11 12 (.D 14)))) (.F 15 12 (.F 11 8 (.F 11 14 (.D 14))))) (.F 15 11 (.F 15 12 (.F 8 11 (.F 8 14 (.D 14)))))) (.F 9 15 (.S 8 11 (.S 8 12 (.S 11 14 (.F 12 15 (.F 14 15 (.L 17255125583187747585 14384311203020177700))) (.F 11 15 (.F 12 14 (.F 14 15 (.L 17255636860357124865 13229031246004257060))))) (.S 8 14 (.S 11 12 (.F 12 15 (.F 14 15 (.L 17255125583187747585 14384311203020177700))) (.F 11 15 (.F 12 14 (.F 12 15 (.L 13292081069288923905 14384311203020177700))))) (.F 8 15 (.S 11 12 (.F 12 14 (.F 14 15 (.L 17264133397964605185 11276546122328342820))) (.F 11 14 (.F 12 14 (.F 12 15 (.L 10049471749691089665 14384311203020177700)))))))) (.S 8 12 (.S 8 14 (.S 11 12 (.F 11 15 (.F 14 15 (.L 17255636860357124865 13229031246004257060))) (.F 11 14 (.F 11 15 (.F 12 15 (.L 13292081069288923905 14384311203020177700))))) (.F 8 15 (.S 11 12 (.F 11 14 (.F 14 15 (.L 17264644675133982465 11202393958672007460))) (.F 11 14 (.F 11 15 (.F 12 14 (.L 10123623913347425025 13229031246004257060))))))) (.F 8 14 (.F 8 15 (.S 11 12 (.S 11 14 (.F 12 15 (.L 10049471749691089665 14384311203020177700)) (.F 11 15 (.F 12 14 (.L 10123623913347425025 13229031246004257060)))) (.F 11 14 (.D 11)))))))))) (.F 13 15 (.S 8 11 (.S 8 12 (.S 14 9 (.S 14 11 (.F 15 9 (.F 12 15 (.L 15561772123564876545 14519419260292333860))) (.F 14 12 (.F 15 9 (.F 11 15 (.L 15561772123564876545 11276546122328342820))))) (.F 14 11 (.F 9 12 (.F 9 15 (.D 14))))) (.S 8 14 (.S 14 9 (.S 9 12 (.F 15 11 (.F 12 15 (.L 13292081069288923905 15562565386811506980))) (.F 9 15 (.F 12 11 (.F 12 15 (.L 15561772123564876545 14519419260292333860))))) (.F 14 12 (.S 9 11 (.F 15 9 (.F 12 15 (.L 15561772123564876545 11276546122328342820))) (.F 9 12 (.F 9 15 (.F 11 15 (.L 13292081069288923905 15562565386811506980))))))) (.F 8 15 (.S 14 9 (.S 14 11 (.F 12 9 (.F 12 15 (.L 10049471749691089665 15562565386811506980))) (.F 14 12 (.S 9 11 (.F 12 15 (.L 15561772123564876545 14519419260292333860)) (.F 9 15 (.F 11 12 (.L 15561772123564876545 11276546122328342820)))))) (.F 14 11 (.F 9 12 (.F 9 15 (.F 12 14 (.L 10049471749691089665 15562565386811506980))))))))) (.S 8 12 (.S 8 14 (.S 14 9 (.S 9 11 (.F 15 11 (.F 12 15 (.L 14447361026304844545 15561790162426954020))) (.F 9 15 (.F 11 12 (.F 11 15 (.L 15562283400734253825 13364139303276413220))))) (.F 14 11 (.S 9 11 (.F 15 9 (.F 12 15 (.L 14447361026304844545 15561790162426954020))) (.F 9 12 (.F 9 15 (.F 11 15 (.L 13292081069288923905 15562565386811506980))))))) (.F 8 15 (.S 14 9 (.S 14 11 (.S 9 12 (.F 11 15 (.L 10049471749691089665 15562565386811506980)) (.F 9 15 (.F 11 12 (.L 15562283400734253825 11202393958672007460)))) (.F 14 12 (.F 11 9 (.F 11 15 (.L 10123623913347425025 15561790162426954020))))) (.F 14 11 (.F 14 12 (.F 9 11 (.F 9 15 (.L 10123623913347425025 15561790162426954020)))))))) (.F 8 14 (.F 8 15 (.S 14 9 (.S 9 11 (.F 12 11 (.F 12 15 (.L 14447361026304844545 15561790162426954020))) (.F 9 12 (.F 11 12 (.F 11 15 (.L 13292081069288923905 15562565386811506980))))) (.S 9 11 (.S 9 12 (.S 11 14 (.F 12 15 (.L 10049471749691089665 15562565386811506980)) (.F 11 15 (.F 12 14 (.L 13292081069288923905 15562565386811506980)))) (.F 9 15 (.F 12 11 (.F 12 14 (.L 10123623913347425025 15561790162426954020))))) (.F 9 12 (.F 9 15 (.F 11 12 (.F 11 14 (.L 10049471749691089665 15562565386811506980)))))))))))))) (.S 10 8 (.Y 8 13 [14] (.S 14 9 (.S 9 11 (.S 14 12 (.F 12 15 (.F 15 11 (.F 13 15 (.L 13224527070851834625 14519419260292333860)))) (.F 14 15 (.D 15))) (.S 9 12 (.S 14 11 (.F 11 15 (.F 15 12 (.F 13 15 (.L 13224527070851834625 14519419260292333860)))) (.F 14 15 (.D 15))) (.F 9 15 (.S 14 11 (.F 11 12 (.F 15 12 (.F 13 15 (.L 14379807027867755265 11202393958672007460)))) (.F 14 12 (.F 12 11 (.F 15 11 (.F 13 15 (.L 13224527070851834625 11276546122328342820))))))))) (.S 14 11 (.S 14 12 (.S 11 9 (.F 12 15 (.F 15 9 (.F 13 15 (.L 14379807027867755265 11202393958672007460)))) (.F 11 15 (.F 12 9 (.F 15 9 (.F 13 15 (.L 13224527070851834625 11276546122328342820)))))) (.F 14 15 (.F 15 9 (.F 11 12 (.D 15))))) (.F 14 12 (.F 14 15 (.F 15 9 (.F 12 11 (.D 15))))))) (.F 8 15 (.S 13 9 (.S 14 11 (.S 13 12 (.F 14 15 (.S 9 11 (.F 12 15 (.L 10049471749691089665 14384311203020177700)) (.F 9 15 (.F 11 12 (.L 10049471749691089665 10938494675567280420))))) (.F 13 15 (.F 14 12 (.S 9 11 (.F 12 15 (.L 10049471749691089665 14384311203020177700)) (.F 9 12 (.F 11 15 (.L 10049471749691089665 15562565386811506980))))))) (.F 14 12 (.F 14 15 (.F 13 11 (.S 9 12 (.F 11 15 (.L 9779238180131250945 17255918846434378020)) (.F 9 15 (.F 11 12 (.L 9779238180131250945 11276546122328342820)))))))) (.S 13 11 (.S 13 12 (.F 14 9 (.F 14 15 (.S 9 11 (.F 12 15 (.L 9779238180131250945 14519419260292333860)) (.F 9 12 (.F 11 15 (.L 9779238180131250945 17255918846434378020)))))) (.F 13 15 (.F 14 9 (.F 14 12 (.S 9 11 (.F 12 15 (.L 9779238180131250945 14519419260292333860)) (.F 9 15 (.F 11 12 (.L 9779238180131250945 11276546122328342820)))))))) (.F 13 12 (.F 13 15 (.F 14 9 (.F 14 11 (.S 9 12 (.F 11 15 (.L 10049471749691089665 15562565386811506980)) (.F 9 15 (.F 11 12 (.L 10049471749691089665 10938494675567280420)))))))))))) (.S 10 9 (.Y 9 13 [14] (.S 14 8 (.S 8 11 (.S 14 12 (.F 12 15 (.F 15 11 (.F 13 15 (.L 13292081069288923905 14384311203020177700)))) (.F 14 15 (.D 15))) (.S 8 12 (.S 14 11 (.F 11 15 (.F 15 12 (.F 13 15 (.L 13292081069288923905 14384311203020177700)))) (.F 14 15 (.D 15))) (.F 8 15 (.S 14 11 (.F 11 12 (.F 15 12 (.F 13 15 (.L 10049471749691089665 14384311203020177700)))) (.F 14 12 (.F 12 11 (.F 15 11 (.F 13 15 (.L 10123623913347425025 13229031246004257060))))))))) (.S 14 11 (.S 14 12 (.S 11 8 (.F 12 15 (.F 15 8 (.F 13 15 (.L 10049471749691089665 14384311203020177700)))) (.F 11 15 (.F 12 8 (.F 15 8 (.F 13 15 (.L 10123623913347425025 13229031246004257060)))))) (.F 14 15 (.F 15 8 (.F 11 12 (.D 15))))) (.F 14 12 (.F 14 15 (.F 15 8 (.F 12 11 (.D 15))))))) (.F 9 15 (.S 13 8 (.S 14 11 (.S 13 12 (.F 14 15 (.S 8 11 (.F 12 15 (.L 17255125583187747585 10938494675567280420)) (.F 8 15 (.F 11 12 (.L 10049471749691089665 10938494675567280420))))) (.F 13 15 (.F 14 12 (.S 8 11 (.F 12 15 (.L 15561772123564876545 11276546122328342820)) (.F 8 12 (.F 11 15 (.L 13224527070851834625 11276546122328342820))))))) (.F 14 12 (.F 14 15 (.F 13 11 (.S 8 12 (.F 11 15 (.L 13224527070851834625 11276546122328342820)) (.F 8 15 (.F 11 12 (.L 9779238180131250945 11276546122328342820)))))))) (.S 13 11 (.S 13 12 (.F 14 8 (.F 14 15 (.S 8 11 (.F 12 15 (.L 17255125583187747585 10938494675567280420)) (.F 8 12 (.F 11 15 (.L 13292081069288923905 10938494675567280420)))))) (.F 13 15 (.F 14 8 (.F 14 12 (.S 8 11 (.F 12 15 (.L 15561772123564876545 11276546122328342820)) (.F 8 15 (.F 11 12 (.L 9779238180131250945 11276546122328342820)))))))) (.F 13 12 (.F 13 15 (.F 14 8 (.F 14 11 (.S 8 12 (.F 11 15 (.L 13292081069288923905 10938494675567280420)) (.F 8 15 (.F 11 12 (.L 10049471749691089665 10938494675567280420)))))))))))) (.F 10 15 (.Y 15 13 [14] (.S 15 8 (.S 8 11 (.S 13 9 (.F 14 11 (.F 9 12 (.F 12 14 (.L 10049471749691089665 15562565386811506980)))) (.F 13 12 (.F 14 9 (.F 14 11 (.F 9 12 (.L 10049471749691089665 15562565386811506980)))))) (.S 8 12 (.S 13 9 (.F 14 11 (.F 14 12 (.F 9 11 (.L 10123623913347425025 15561790162426954020)))) (.F 13 11 (.F 14 9 (.F 14 12 (.F 9 11 (.L 10123623913347425025 15561790162426954020)))))) (.F 8 14 (.S 13 9 (.S 9 11 (.F 12 11 (.F 12 14 (.L 10123623913347425025 15561790162426954020))) (.F 9 12 (.F 11 12 (.F 11 14 (.L 10049471749691089665 15562565386811506980))))) (.S 9 11 (.S 9 12 (.S 11 13 (.F 12 14 (.L 10123623913347425025 15561790162426954020)) (.F 11 14 (.F 12 13 (.L 10049471749691089665 15562565386811506980)))) (.F 9 14 (.F 12 11 (.F 12 13 (.L 9929688338635376385 15561790162426954020))))) (.F 9 12 (.F 9 14 (.F 11 12 (.F 11 13 (.L 9923354052180264705 15562565386811506980)))))))))) (.F 15 9 (.S 9 11 (.S 13 8 (.F 14 11 (.F 8 12 (.F 12 14 (.L 15562283400734253825 11202393958672007460)))) (.F 13 12 (.F 14 8 (.F 14 11 (.F 8 12 (.L 15562283400734253825 11202393958672007460)))))) (.S 9 12 (.S 13 8 (.F 14 11 (.F 14 12 (.F 8 11 (.L 15561772123564876545 11276546122328342820)))) (.F 13 11 (.F 14 8 (.F 14 12 (.F 8 11 (.L 15561772123564876545 11276546122328342820)))))) (.F 9 14 (.S 13 8 (.S 8 11 (.F 12 11 (.F 12 14 (.L 15561772123564876545 11276546122328342820))) (.F 8 12 (.F 11 12 (.F 11 14 (.L 15562283400734253825 11202393958672007460))))) (.S 8 11 (.S 8 12 (.S 11 13 (.F 12 14 (.L 15561772123564876545 11276546122328342820)) (.F 11 14 (.F 12 13 (.L 15562283400734253825 11202393958672007460)))) (.F 8 14 (.F 12 11 (.F 12 13 (.L 15705887995613890305 10938494675567280420))))) (.F 8 12 (.F 8 14 (.F 11 12 (.F 11 13 (.L 15706399272783267585 10932160389112168740)))))))))))) (.F 15 8 (.F 15 9 (.S 13 8 (.S 13 11 (.F 14 9 (.F 11 12 (.F 12 14 (.L 9779238180131250945 11276546122328342820)))) (.F 13 12 (.F 14 9 (.F 11 12 (.F 11 14 (.L 10049471749691089665 10938494675567280420)))))) (.S 13 9 (.S 13 11 (.F 14 8 (.F 11 12 (.F 12 14 (.L 9779238180131250945 11276546122328342820)))) (.F 13 12 (.F 14 8 (.F 11 12 (.F 11 14 (.L 10049471749691089665 10938494675567280420)))))) (.F 13 11 (.F 13 12 (.F 14 8 (.F 11 9 (.D 12)))))))))))))) (.S 7 10 (.Y 8 14 [15] (.S 8 11 (.S 14 9 (.S 9 12 (.S 14 13 (.F 13 15 (.F 15 11 (.F 12 15 (.L 15634623024873031425 13364139303276413220)))) (.F 14 15 (.D 15))) (.S 9 13 (.S 14 12 (.F 12 15 (.F 15 11 (.F 13 15 (.L 13301088884065781505 14519419260292333860)))) (.F 14 15 (.D 15))) (.F 9 15 (.S 14 12 (.F 12 13 (.F 15 11 (.F 13 15 (.L 15705887995613890305 11276546122328342820)))) (.F 14 13 (.F 13 12 (.F 15 11 (.F 12 15 (.L 11377928822430320385 14519419260292333860))))))))) (.S 14 12 (.S 14 13 (.S 11 9 (.F 15 9 (.F 12 15 (.D 13))) (.F 11 15 (.S 9 12 (.F 9 15 (.F 13 15 (.L 15633779151880135425 13684739161173559140))) (.F 9 13 (.F 9 15 (.F 12 15 (.L 13301088884065781505 11276546122328342820))))))) (.F 14 15 (.F 15 9 (.F 12 13 (.D 15))))) (.F 14 13 (.F 14 15 (.F 15 9 (.F 13 12 (.D 15))))))) (.S 8 12 (.S 14 9 (.S 9 11 (.S 14 13 (.F 13 15 (.F 15 11 (.F 12 15 (.L 15633847800488478465 14519419260292333860)))) (.F 14 15 (.D 15))) (.S 9 13 (.S 14 11 (.F 11 15 (.F 15 12 (.F 13 15 (.L 13301088884065781505 14519419260292333860)))) (.F 14 15 (.D 15))) (.F 9 15 (.S 14 11 (.F 11 13 (.F 15 12 (.F 13 15 (.L 11004218027173693185 14519419260292333860)))) (.F 14 13 (.F 13 11 (.F 15 11 (.F 12 15 (.L 11004218027173693185 14519419260292333860))))))))) (.S 14 11 (.S 14 13 (.S 11 9 (.F 13 15 (.F 15 9 (.F 12 15 (.L 15633779151880135425 14839243893804926820)))) (.F 11 15 (.F 13 9 (.F 15 9 (.F 12 15 (.L 14456368841081702145 11202393958672007460)))))) (.F 14 15 (.F 15 9 (.F 11 13 (.D 15))))) (.F 14 13 (.F 14 15 (.F 15 9 (.F 13 11 (.D 15))))))) (.S 8 13 (.S 14 9 (.S 9 11 (.S 14 12 (.F 12 15 (.F 15 11 (.F 13 15 (.L 15633847800488478465 14519419260292333860)))) (.F 14 15 (.D 15))) (.S 9 12 (.S 14 11 (.F 11 15 (.F 15 12 (.F 13 15 (.L 15634623024873031425 13364139303276413220)))) (.F 14 15 (.D 15))) (.F 9 15 (.S 14 11 (.F 11 12 (.F 15 12 (.F 13 15 (.L 11206897598296442625 14519419260292333860)))) (.F 14 12 (.F 12 11 (.F 15 11 (.F 13 15 (.L 13368642942900848385 11276546122328342820))))))))) (.S 14 11 (.S 14 12 (.S 11 9 (.F 12 15 (.F 15 9 (.F 13 15 (.L 15633847800488478465 11276546122328342820)))) (.F 11 15 (.F 12 9 (.F 15 9 (.F 13 15 (.L 15634623024873031425 11202393958672007460)))))) (.F 14 15 (.F 15 9 (.F 11 12 (.D 15))))) (.F 14 12 (.F 14 15 (.F 15 9 (.F 12 11 (.D 15))))))) (.F 8 15 (.S 14 9 (.S 15 11 (.S 14 12 (.F 15 13 (.S 9 11 (.F 12 13 (.L 10123623913347425025 13388627623112902500)) (.F 9 13 (.F 11 12 (.L 10132631728124282625 13364139303276413220))))) (.F 14 13 (.F 15 12 (.S 9 11 (.F 12 13 (.L 10225024652311480065 14519419260292333860)) (.F 9 12 (.F 11 13 (.L 10225799876696033025 13364139303276413220))))))) (.F 15 12 (.F 15 13 (.F 14 11 (.S 9 12 (.F 11 13 (.L 14447361026304844545 15850952989752723300)) (.F 9 13 (.F 11 12 (.L 10058479564467947265 14519419260292333860)))))))) (.S 14 11 (.S 14 12 (.F 15 9 (.F 15 13 (.S 9 11 (.F 12 13 (.L 15633847800488478465 11276546122328342820)) (.F 9 12 (.F 11 13 (.L 15634623024873031425 11202393958672007460)))))) (.F 14 13 (.F 15 9 (.F 15 12 (.S 9 11 (.F 12 13 (.L 14447361026304844545 11226882278508496740)) (.F 9 13 (.F 11 12 (.L 14456368841081702145 11202393958672007460)))))))) (.F 14 12 (.F 14 13 (.F 15 9 (.F 15 11 (.S 9 12 (.F 11 13 (.L 10123623913347425025 13684739161173559140)) (.F 9 13 (.F 11 12 (.L 13301088884065781505 11276546122328342820)))))))))))))) (.S 8 11 (.S 8 12 (.S 14 9 (.S 14 11 (.S 14 13 (.F 15 9 (.F 13 12 (.D 15))) (.F 14 15 (.F 15 12 (.F 9 13 (.D 13))))) (.S 14 12 (.S 14 13 (.F 15 9 (.F 13 11 (.D 15))) (.F 14 15 (.F 15 11 (.F 9 13 (.D 13))))) (.F 14 13 (.F 14 15 (.F 15 11 (.F 9 12 (.D 13))))))) (.S 14 11 (.F 14 13 (.F 14 15 (.F 15 9 (.F 9 12 (.D 13))))) (.F 14 12 (.F 14 13 (.F 14 15 (.F 15 9 (.F 9 11 (.D 13)))))))) (.F 8 13 (.S 14 9 (.S 14 11 (.S 14 12 (.F 15 9 (.F 12 13 (.D 15))) (.F 14 15 (.F 15 12 (.F 9 13 (.D 12))))) (.S 14 12 (.S 14 13 (.F 15 9 (.F 12 11 (.D 15))) (.F 14 15 (.F 15 11 (.F 9 13 (.D 12))))) (.F 14 13 (.F 14 15 (.F 15 11 (.F 9 12 (.D 12))))))) (.S 14 11 (.F 14 12 (.F 14 15 (.F 15 9 (.F 9 13 (.D 12))))) (.F 14 12 (.F 14 13 (.F 14 15 (.F 15 9 (.F 9 11 (.D 12)))))))))) (.F 8 12 (.F 8 13 (.S 14 9 (.S 14 11 (.S 9 12 (.F 15 11 (.F 14 13 (.D 15))) (.S 9 13 (.F 15 11 (.F 14 12 (.D 15))) (.F 9 15 (.F 15 12 (.F 11 13 (.D 14)))))) (.S 14 12 (.F 14 15 (.F 15 11 (.F 9 13 (.D 11)))) (.F 14 13 (.F 14 15 (.F 15 11 (.F 9 12 (.D 11))))))) (.S 14 11 (.S 14 12 (.F 14 15 (.F 15 9 (.F 9 13 (.D 11)))) (.F 14 13 (.F 14 15 (.F 15 9 (.F 9 12 (.D 11)))))) (.F 14 12 (.D 14)))))))) (.S 7 11 (.Y 10 14 [15] (.S 14 8 (.S 14 9 (.S 13 8 (.S 13 12 (.F 15 9 (.F 11 15 (.F 12 15 (.L 11010552313628804865 13364139303276413220)))) (.F 13 15 (.F 15 9 (.F 11 12 (.F 12 15 (.L 15633812137496355585 14519419260292333860)))))) (.S 13 9 (.S 13 12 (.F 15 8 (.F 11 15 (.F 12 15 (.L 13301088884065781505 14519419260292333860)))) (.F 13 15 (.F 15 8 (.F 11 12 (.F 12 15 (.L 15633812137496355585 14519419260292333860)))))) (.F 13 12 (.F 13 15 (.F 15 8 (.F 11 9 (.D 12))))))) (.S 14 13 (.S 8 11 (.F 15 9 (.F 15 12 (.F 9 13 (.D 12)))) (.S 8 12 (.S 13 9 (.F 15 9 (.F 15 11 (.F 12 15 (.L 14447361026304844545 11377911198300274980)))) (.F 13 15 (.F 15 9 (.F 15 12 (.F 9 11 (.L 14447361026304844545 11377911198300274980)))))) (.F 8 15 (.S 13 9 (.S 9 12 (.F 15 11 (.F 12 15 (.L 10224988989319357185 14600492777854764900))) (.F 9 15 (.F 12 11 (.F 12 15 (.L 14447361026304844545 11377911198300274980))))) (.F 13 12 (.S 9 11 (.F 15 9 (.F 12 15 (.L 14447361026304844545 11377911198300274980))) (.F 9 12 (.F 9 15 (.F 11 15 (.L 10224988989319357185 11154676250401867620)))))))))) (.F 14 15 (.S 8 11 (.S 9 12 (.S 9 13 (.F 12 15 (.D 13)) (.F 9 15 (.F 12 13 (.D 13)))) (.F 9 13 (.F 9 15 (.F 12 13 (.D 12))))) (.S 8 12 (.S 13 9 (.S 9 12 (.F 11 15 (.D 13)) (.F 9 15 (.F 13 12 (.F 11 15 (.L 11010552313628804865 17264115773834559780))))) (.F 13 12 (.F 9 11 (.F 9 15 (.F 13 15 (.L 11010552313628804865 17255143622049825060)))))) (.F 8 13 (.S 13 9 (.S 9 12 (.F 15 11 (.F 12 15 (.L 14447361026304844545 17264115773834559780))) (.F 9 15 (.F 12 11 (.F 12 15 (.L 14447361026304844545 17264115773834559780))))) (.F 13 12 (.S 9 11 (.F 15 9 (.F 12 15 (.L 11010552313628804865 17255143622049825060))) (.F 9 12 (.F 9 15 (.F 11 15 (.L 17259611598682137345 11154676250401867620))))))))))))) (.S 14 9 (.S 14 13 (.S 9 11 (.F 15 8 (.F 15 12 (.F 8 13 (.D 12)))) (.S 9 12 (.S 13 8 (.F 15 8 (.F 15 11 (.F 12 15 (.L 10224988989319357185 14519419260292333860)))) (.F 13 15 (.F 15 8 (.F 15 12 (.F 8 11 (.L 10224988989319357185 14519419260292333860)))))) (.F 9 15 (.S 13 8 (.S 8 12 (.F 15 11 (.F 12 15 (.L 14523922899916769025 11377911198300274980))) (.F 8 15 (.F 12 11 (.F 12 15 (.L 10224988989319357185 14519419260292333860))))) (.F 13 12 (.S 8 11 (.F 15 8 (.F 12 15 (.L 10224988989319357185 14519419260292333860))) (.F 8 12 (.F 8 15 (.F 11 15 (.L 9929688338635376385 11377911198300274980)))))))))) (.F 14 15 (.S 9 11 (.S 8 12 (.S 8 13 (.F 12 15 (.D 13)) (.F 8 15 (.F 12 13 (.D 13)))) (.F 8 13 (.F 8 15 (.F 12 13 (.D 12))))) (.S 9 12 (.S 13 8 (.S 8 12 (.F 11 15 (.D 13)) (.F 8 15 (.F 13 12 (.F 11 15 (.L 13368642942900848385 17255918846434378020))))) (.F 13 12 (.F 8 11 (.F 8 15 (.F 13 15 (.L 15705887995613890305 17255918846434378020)))))) (.F 9 13 (.S 13 8 (.S 8 12 (.F 15 11 (.F 12 15 (.L 17259611598682137345 14519419260292333860))) (.F 8 15 (.F 12 11 (.F 12 15 (.L 17259611598682137345 14519419260292333860))))) (.F 13 12 (.S 8 11 (.F 15 8 (.F 12 15 (.L 17264133397964605185 14519419260292333860))) (.F 8 12 (.F 8 15 (.F 11 15 (.L 9929688338635376385 17264115773834559780)))))))))))) (.F 14 13 (.F 14 15 (.S 13 8 (.F 8 12 (.S 9 11 (.F 15 9 (.F 12 15 (.L 17255636860357124865 11377911198300274980))) (.F 9 12 (.F 9 15 (.F 11 15 (.L 17255636860357124865 11377911198300274980)))))) (.S 8 11 (.S 8 12 (.F 15 9 (.F 9 12 (.D 13))) (.F 8 15 (.S 9 12 (.S 9 13 (.F 12 15 (.L 10224988989319357185 17255918846434378020)) (.F 9 15 (.F 12 13 (.L 10224988989319357185 17255918846434378020)))) (.F 9 13 (.D 9))))) (.F 8 12 (.F 8 15 (.S 13 9 (.F 9 12 (.F 11 15 (.L 10224988989319357185 17255918846434378020))) (.F 13 12 (.F 9 11 (.F 9 15 (.L 17255636860357124865 11377911198300274980))))))))))))) (.S 10 8 (.Y 8 14 [15] (.S 13 9 (.S 9 12 (.S 13 14 (.F 14 15 (.F 15 11 (.F 12 15 (.L 14447361026304844545 17264115773834559780)))) (.F 13 15 (.D 15))) (.S 9 14 (.S 13 12 (.F 12 15 (.F 15 11 (.F 14 15 (.L 14447361026304844545 17264115773834559780)))) (.F 13 15 (.D 15))) (.F 9 15 (.S 13 12 (.F 12 14 (.F 15 11 (.F 14 15 (.L 13301088884065781505 11276546122328342820)))) (.F 13 14 (.F 14 12 (.F 15 11 (.F 12 15 (.L 14447361026304844545 11377911198300274980))))))))) (.S 13 12 (.S 13 14 (.S 11 9 (.F 15 9 (.F 12 15 (.D 14))) (.F 11 15 (.S 9 12 (.F 9 15 (.F 14 15 (.L 17255076100870578945 13684739161173559140))) (.F 9 14 (.F 9 15 (.F 12 15 (.L 14447361026304844545 11377911198300274980))))))) (.F 13 15 (.F 15 9 (.F 12 14 (.D 15))))) (.F 13 14 (.F 13 15 (.F 15 9 (.F 14 12 (.D 15))))))) (.F 8 13 (.S 14 9 (.S 14 11 (.S 14 12 (.F 15 9 (.F 12 13 (.D 15))) (.F 14 15 (.F 15 12 (.F 9 13 (.D 12))))) (.S 14 12 (.S 14 13 (.F 15 9 (.F 12 11 (.D 15))) (.F 14 15 (.F 15 11 (.F 9 13 (.D 12))))) (.F 14 13 (.F 14 15 (.F 15 11 (.F 9 12 (.D 12))))))) (.S 14 11 (.F 14 12 (.F 14 15 (.F 15 9 (.F 9 13 (.D 12))))) (.F 14 12 (.F 14 13 (.F 14 15 (.F 15 9 (.F 9 11 (.D 12)))))))))) (.S 10 9 (.Y 9 14 [15] (.S 13 8 (.S 8 12 (.S 13 14 (.F 14 15 (.F 15 11 (.F 12 15 (.L 17259611598682137345 14519419260292333860)))) (.F 13 15 (.D 15))) (.S 8 14 (.S 13 12 (.F 12 15 (.F 15 11 (.F 14 15 (.L 17259611598682137345 14519419260292333860)))) (.F 13 15 (.D 15))) (.F 8 15 (.S 13 12 (.F 12 14 (.F 15 11 (.F 14 15 (.L 10123623913347425025 13388627623112902500)))) (.F 13 14 (.F 14 12 (.F 15 11 (.F 12 15 (.L 10224988989319357185 14519419260292333860))))))))) (.S 13 12 (.S 13 14 (.S 11 8 (.F 15 8 (.F 12 15 (.D 14))) (.F 11 15 (.S 8 12 (.F 8 15 (.F 14 15 (.L 10224988989319357185 17279565902470219620))) (.F 8 14 (.F 8 15 (.F 12 15 (.L 10224988989319357185 14519419260292333860))))))) (.F 13 15 (.F 15 8 (.F 12 14 (.D 15))))) (.F 13 14 (.F 13 15 (.F 15 8 (.F 14 12 (.D 15))))))) (.F 9 13 (.S 14 8 (.S 14 11 (.S 14 12 (.F 15 8 (.F 12 13 (.D 15))) (.F 14 15 (.F 15 12 (.F 8 13 (.D 12))))) (.S 14 12 (.S 14 13 (.F 15 8 (.F 12 11 (.D 15))) (.F 14 15 (.F 15 11 (.F 8 13 (.D 12))))) (.F 14 13 (.F 14 15 (.F 15 11 (.F 8 12 (.D 12))))))) (.S 14 11 (.F 14 12 (.F 14 15 (.F 15 8 (.F 8 13 (.D 12))))) (.F 14 12 (.F 14 13 (.F 14 15 (.F 15 8 (.F 8 11 (.D 12)))))))))) (.F 10 13 (.Y 13 14 [15] (.S 8 11 (.S 9 12 (.S 9 14 (.F 15 8 (.F 12 15 (.D 14))) (.F 9 15 (.F 15 8 (.F 12 14 (.D 14))))) (.F 9 14 (.F 9 15 (.F 15 8 (.F 12 14 (.D 12)))))) (.S 8 12 (.S 8 14 (.S 14 9 (.F 15 9 (.F 15 11 (.F 12 15 (.L 14447361026304844545 11377911198300274980)))) (.F 14 15 (.F 15 9 (.F 15 11 (.F 9 12 (.L 17255636860357124865 11377911198300274980)))))) (.F 8 15 (.S 14 9 (.S 14 12 (.F 15 9 (.F 11 15 (.L 10224988989319357185 11276546122328342820))) (.F 14 15 (.F 15 11 (.F 9 12 (.L 10224988989319357185 17255918846434378020))))) (.F 14 12 (.F 9 11 (.F 9 15 (.D 14))))))) (.F 8 14 (.F 8 15 (.S 14 9 (.F 15 11 (.F 9 12 (.F 12 15 (.L 10224988989319357185 14519419260292333860)))) (.F 14 12 (.F 15 9 (.F 15 11 (.F 9 12 (.L 10224988989319357185 11276546122328342820)))))))))) (.S 13 8 (.Y 8 14 [15] (.S 15 9 (.S 15 11 (.S 9 12 (.F 12 14 (.D 14)) (.F 9 14 (.F 12 14 (.D 12)))) (.F 15 12 (.F 15 14 (.F 9 11 (.D 12))))) (.F 15 11 (.F 9 12 (.F 9 14 (.F 12 15 (.D 14)))))) (.F 8 12 (.Y 9 14 [15] (.S 14 11 (.F 15 9 (.F 14 12 (.D 15))) (.F 14 12 (.F 14 15 (.F 9 11 (.D 15))))) (.F 9 11 (.F 9 12 (.D 14)))))) (.F 13 9 (.Y 8 14 [15] (.S 8 11 (.F 15 9 (.F 12 14 (.F 12 15 (.D 14)))) (.S 8 12 (.S 14 9 (.F 15 11 (.F 12 15 (.D 14))) (.F 14 11 (.F 14 15 (.F 12 9 (.D 15))))) (.F 8 15 (.Y 9 14 [15] (.F 15 11 (.F 12 14 (.D 12))) (.F 9 12 (.F 14 11 (.F 14 12 (.D 15)))))))) (.F 8 11 (.F 8 12 (.F 14 9 (.F 14 12 (.F 14 15 (.D 15)))))))))))))) (.F 7 12 (.Y 10 14 [15] (.S 14 8 (.S 14 9 (.S 13 8 (.S 13 11 (.F 15 9 (.F 11 15 (.F 12 15 (.L 11004218027173693185 14519419260292333860)))) (.F 13 15 (.F 15 9 (.F 11 12 (.F 11 15 (.L 13292081069288923905 15706117761836024100)))))) (.S 13 9 (.S 13 11 (.F 15 8 (.F 11 15 (.F 12 15 (.L 13301088884065781505 14519419260292333860)))) (.F 13 15 (.F 15 8 (.F 11 12 (.F 11 15 (.L 13292081069288923905 15706117761836024100)))))) (.F 13 11 (.F 13 15 (.F 15 8 (.F 11 9 (.D 12))))))) (.S 14 13 (.S 8 11 (.S 13 9 (.F 15 9 (.F 15 11 (.F 12 15 (.L 13292081069288923905 11378158588652454180)))) (.F 13 15 (.F 15 9 (.F 15 11 (.F 9 12 (.L 13292081069288923905 11378158588652454180)))))) (.S 8 12 (.F 15 9 (.F 15 11 (.F 9 13 (.D 11)))) (.F 8 15 (.S 13 9 (.S 9 11 (.F 15 11 (.F 12 15 (.L 13292081069288923905 14600492777854764900))) (.F 9 15 (.F 11 12 (.F 11 15 (.L 13292081069288923905 11378158588652454180))))) (.F 13 11 (.S 9 11 (.F 15 9 (.F 12 15 (.L 9977265721584460545 14839243893804926820))) (.F 9 12 (.F 9 15 (.F 11 15 (.L 13292081069288923905 11378158588652454180)))))))))) (.F 14 15 (.S 8 11 (.S 13 9 (.S 9 11 (.F 12 15 (.D 13)) (.F 9 15 (.F 13 11 (.F 12 15 (.L 11004218027173693185 17264363164186738980))))) (.F 13 11 (.F 9 12 (.F 9 15 (.F 13 15 (.L 11004218027173693185 17255918846434378020)))))) (.S 8 12 (.S 9 11 (.S 9 13 (.F 11 15 (.D 13)) (.F 9 15 (.F 11 13 (.D 13)))) (.F 9 13 (.F 9 15 (.F 11 13 (.D 11))))) (.F 8 13 (.S 13 9 (.S 9 11 (.F 15 11 (.F 12 15 (.L 13292081069288923905 17264363164186738980))) (.F 9 15 (.F 11 12 (.F 11 15 (.L 13292081069288923905 17264363164186738980))))) (.F 13 11 (.S 9 11 (.F 15 9 (.F 12 15 (.L 11134691570189813505 14447430776421098340))) (.F 9 12 (.F 9 15 (.F 11 15 (.L 11004218027173693185 17255918846434378020))))))))))))) (.S 14 9 (.S 14 13 (.S 9 11 (.S 13 8 (.F 15 8 (.F 15 11 (.F 12 15 (.L 10225236379671536385 13364139303276413220)))) (.F 13 15 (.F 15 8 (.F 15 11 (.F 8 12 (.L 10225236379671536385 13364139303276413220)))))) (.S 9 12 (.F 15 8 (.F 15 11 (.F 8 13 (.D 11)))) (.F 9 15 (.S 13 8 (.S 8 11 (.F 15 11 (.F 12 15 (.L 13368642942900848385 11378158588652454180))) (.F 8 15 (.F 11 12 (.F 11 15 (.L 10225236379671536385 13364139303276413220))))) (.F 13 11 (.S 8 11 (.F 15 8 (.F 12 15 (.L 9923354052180264705 11378158588652454180))) (.F 8 12 (.F 8 15 (.F 11 15 (.L 10225236379671536385 13364139303276413220)))))))))) (.F 14 15 (.S 9 11 (.S 13 8 (.S 8 11 (.F 12 15 (.D 13)) (.F 8 15 (.F 13 11 (.F 12 15 (.L 17259647261674260225 14519419260292333860))))) (.F 13 11 (.F 8 12 (.F 8 15 (.F 13 15 (.L 15706399272783267585 17255143622049825060)))))) (.S 9 12 (.S 8 11 (.S 8 13 (.F 11 15 (.D 13)) (.F 8 15 (.F 11 13 (.D 13)))) (.F 8 13 (.F 8 15 (.F 11 13 (.D 11))))) (.F 9 13 (.S 13 8 (.S 8 11 (.F 15 11 (.F 12 15 (.L 17259858989034316545 13364139303276413220))) (.F 8 15 (.F 11 12 (.F 11 15 (.L 17259858989034316545 13364139303276413220))))) (.F 13 11 (.S 8 11 (.F 15 8 (.F 12 15 (.L 9923354052180264705 17264363164186738980))) (.F 8 12 (.F 8 15 (.F 11 15 (.L 9923354052180264705 17264363164186738980)))))))))))) (.F 14 13 (.F 14 15 (.S 13 8 (.F 8 11 (.S 9 11 (.F 15 9 (.F 12 15 (.L 17255125583187747585 11378158588652454180))) (.F 9 12 (.F 9 15 (.F 11 15 (.L 17255125583187747585 11378158588652454180)))))) (.S 8 11 (.S 8 12 (.F 15 9 (.F 9 11 (.D 13))) (.F 8 15 (.S 13 9 (.F 9 11 (.F 12 15 (.L 10225236379671536385 17255143622049825060))) (.F 13 11 (.F 9 12 (.F 9 15 (.L 17255125583187747585 11378158588652454180))))))) (.F 8 12 (.F 8 15 (.S 9 11 (.S 9 13 (.F 11 15 (.L 10225236379671536385 17255143622049825060)) (.F 9 15 (.F 11 13 (.L 10225236379671536385 17255143622049825060)))) (.F 9 13 (.D 9))))))))))) (.S 10 8 (.Y 8 14 [15] (.S 13 9 (.S 9 11 (.S 13 14 (.F 14 15 (.F 15 11 (.F 12 15 (.L 13292081069288923905 17264363164186738980)))) (.F 13 15 (.D 15))) (.S 9 14 (.S 13 11 (.F 11 15 (.F 15 12 (.F 14 15 (.L 13292081069288923905 17264363164186738980)))) (.F 13 15 (.D 15))) (.F 9 15 (.S 13 11 (.F 11 14 (.F 15 12 (.F 14 15 (.L 11004218027173693185 17264363164186738980)))) (.F 13 14 (.F 14 11 (.F 15 11 (.F 12 15 (.L 13292081069288923905 11378158588652454180))))))))) (.S 13 11 (.S 13 14 (.S 11 9 (.F 14 15 (.F 15 9 (.F 12 15 (.L 17255076100870578945 14839243893804926820)))) (.F 11 15 (.F 14 9 (.F 15 9 (.F 12 15 (.L 13292081069288923905 11378158588652454180)))))) (.F 13 15 (.F 15 9 (.F 11 14 (.D 15))))) (.F 13 14 (.F 13 15 (.F 15 9 (.F 14 11 (.D 15))))))) (.F 8 13 (.S 14 9 (.S 14 11 (.S 9 12 (.F 15 11 (.F 14 13 (.D 15))) (.S 9 13 (.F 15 11 (.F 14 12 (.D 15))) (.F 9 15 (.F 15 12 (.F 11 13 (.D 14)))))) (.S 14 12 (.F 14 15 (.F 15 11 (.F 9 13 (.D 11)))) (.F 14 13 (.F 14 15 (.F 15 11 (.F 9 12 (.D 11))))))) (.S 14 11 (.S 14 12 (.F 14 15 (.F 15 9 (.F 9 13 (.D 11)))) (.F 14 13 (.F 14 15 (.F 15 9 (.F 9 12 (.D 11)))))) (.F 14 12 (.D 14)))))) (.S 10 9 (.Y 9 14 [15] (.S 13 8 (.S 8 11 (.S 13 14 (.F 14 15 (.F 15 11 (.F 12 15 (.L 17259858989034316545 13364139303276413220)))) (.F 13 15 (.D 15))) (.S 8 14 (.S 13 11 (.F 11 15 (.F 15 12 (.F 14 15 (.L 17259858989034316545 13364139303276413220)))) (.F 13 15 (.D 15))) (.F 8 15 (.S 13 11 (.F 11 14 (.F 15 12 (.F 14 15 (.L 17259858989034316545 14537573293673711460)))) (.F 13 14 (.F 14 11 (.F 15 11 (.F 12 15 (.L 10225236379671536385 13364139303276413220))))))))) (.S 13 11 (.S 13 14 (.S 11 8 (.F 14 15 (.F 15 8 (.F 12 15 (.L 17255125583187747585 14839177854388832100)))) (.F 11 15 (.F 14 8 (.F 15 8 (.F 12 15 (.L 10225236379671536385 13364139303276413220)))))) (.F 13 15 (.F 15 8 (.F 11 14 (.D 15))))) (.F 13 14 (.F 13 15 (.F 15 8 (.F 14 11 (.D 15))))))) (.F 9 13 (.S 14 8 (.S 14 11 (.S 8 12 (.F 15 11 (.F 14 13 (.D 15))) (.S 8 13 (.F 15 11 (.F 14 12 (.D 15))) (.F 8 15 (.F 15 12 (.F 11 13 (.D 14)))))) (.S 14 12 (.F 14 15 (.F 15 11 (.F 8 13 (.D 11)))) (.F 14 13 (.F 14 15 (.F 15 11 (.F 8 12 (.D 11))))))) (.S 14 11 (.S 14 12 (.F 14 15 (.F 15 8 (.F 8 13 (.D 11)))) (.F 14 13 (.F 14 15 (.F 15 8 (.F 8 12 (.D 11)))))) (.F 14 12 (.D 14)))))) (.F 10 13 (.Y 13 14 [15] (.S 8 11 (.S 8 12 (.F 15 9 (.F 15 11 (.F 9 14 (.D 14)))) (.S 8 14 (.S 14 9 (.F 15 9 (.F 15 11 (.F 12 15 (.L 13292081069288923905 11378158588652454180)))) (.F 14 15 (.F 15 9 (.F 15 12 (.F 9 11 (.L 17255125583187747585 11378158588652454180)))))) (.F 8 15 (.S 14 9 (.S 14 11 (.F 15 9 (.F 12 15 (.L 10049471749691089665 11378158588652454180))) (.F 14 15 (.F 15 12 (.F 9 11 (.L 10225236379671536385 17255143622049825060))))) (.F 14 11 (.F 9 12 (.F 9 15 (.D 14)))))))) (.S 8 12 (.S 8 14 (.F 15 9 (.F 15 11 (.F 9 14 (.D 11)))) (.F 8 15 (.S 9 11 (.S 9 14 (.F 11 15 (.D 14)) (.F 9 15 (.F 11 14 (.D 14)))) (.F 9 14 (.F 9 15 (.F 11 14 (.D 11))))))) (.F 8 14 (.F 8 15 (.S 14 9 (.F 15 11 (.F 15 12 (.F 9 11 (.L 10225236379671536385 13364139303276413220)))) (.F 14 11 (.F 15 9 (.F 15 12 (.F 9 11 (.L 10049471749691089665 11378158588652454180)))))))))) (.S 13 8 (.Y 8 14 [15] (.S 15 9 (.S 15 11 (.S 9 12 (.F 11 14 (.D 14)) (.F 9 14 (.F 11 12 (.D 14)))) (.F 15 12 (.F 11 9 (.F 11 14 (.D 14))))) (.F 15 11 (.F 15 12 (.F 9 11 (.F 9 14 (.D 14)))))) (.F 8 11 (.Y 9 14 [15] (.S 14 11 (.F 15 9 (.F 14 12 (.D 15))) (.F 14 12 (.F 14 15 (.F 9 11 (.D 15))))) (.F 9 11 (.F 9 12 (.D 14)))))) (.F 13 9 (.Y 8 14 [15] (.S 8 11 (.S 14 9 (.F 15 11 (.F 14 12 (.D 15))) (.F 14 12 (.F 14 15 (.F 11 9 (.D 15))))) (.S 8 12 (.F 15 9 (.F 11 14 (.F 11 15 (.D 14)))) (.F 8 15 (.Y 9 14 [15] (.F 15 11 (.F 11 12 (.D 14))) (.F 9 11 (.F 14 11 (.F 14 12 (.D 15)))))))) (.F 8 11 (.F 8 12 (.F 14 9 (.F 14 11 (.F 14 15 (.D 15)))))))))))))))))) (.S 7 10 (.D 7) (.F 7 11 (.F 7 12 (.Y 10 13 [14,15] (.Y 13 14 [15] (.S 13 8 (.S 8 11 (.F 15 9 (.F 15 12 (.F 9 14 (.D 14)))) (.S 8 12 (.F 15 9 (.F 15 11 (.F 9 14 (.D 14)))) (.F 8 15 (.S 14 9 (.S 14 11 (.F 15 9 (.F 12 15 (.L 14523922899916769025 11377911198300274980))) (.F 14 12 (.F 15 9 (.F 11 15 (.L 13368642942900848385 11378158588652454180))))) (.F 14 11 (.F 9 12 (.F 9 15 (.D 14)))))))) (.S 13 9 (.S 9 11 (.F 15 8 (.F 15 12 (.F 8 14 (.D 14)))) (.S 9 12 (.F 15 8 (.F 15 11 (.F 8 14 (.D 14)))) (.F 9 15 (.S 14 8 (.S 14 11 (.F 15 8 (.F 12 15 (.L 10058479564467947265 11378158588652454180))) (.F 14 12 (.F 15 8 (.F 11 15 (.L 13301088884065781505 11378158588652454180))))) (.F 14 11 (.F 8 12 (.F 8 15 (.D 14)))))))) (.F 13 15 (.Y 8 14 [15] (.S 8 11 (.F 15 9 (.F 9 12 (.D 14))) (.F 8 12 (.F 15 9 (.F 9 11 (.D 14))))) (.F 8 11 (.D 8)))))) (.F 13 8 (.F 13 9 (.S 14 8 (.S 14 11 (.F 14 15 (.F 15 9 (.F 12 15 (.L 11206897598296442625 17264363164186738980)))) (.F 14 12 (.F 14 15 (.F 15 9 (.F 11 15 (.L 11281049761952777985 17264115773834559780)))))) (.S 14 9 (.S 14 11 (.F 14 15 (.F 15 8 (.F 12 15 (.L 14523922899916769025 17264115773834559780)))) (.F 14 12 (.F 14 15 (.F 15 8 (.F 11 15 (.L 13368642942900848385 17264363164186738980)))))) (.F 14 11 (.D 14))))))) (.S 10 8 (.Y 8 13 [14,15] (.S 14 9 (.S 14 11 (.S 14 13 (.F 15 9 (.F 13 12 (.D 15))) (.F 14 15 (.F 15 12 (.F 9 13 (.D 13))))) (.S 14 12 (.S 14 13 (.F 15 9 (.F 13 11 (.D 15))) (.F 14 15 (.F 15 11 (.F 9 13 (.D 13))))) (.F 14 13 (.F 14 15 (.F 15 11 (.F 9 12 (.D 13))))))) (.S 14 11 (.F 14 13 (.F 14 15 (.F 15 9 (.F 9 12 (.D 13))))) (.F 14 12 (.F 14 13 (.F 14 15 (.F 15 9 (.F 9 11 (.D 13)))))))) (.D 8)) (.F 10 9 (.Y 9 13 [14,15] (.S 14 8 (.S 14 11 (.S 14 13 (.F 15 8 (.F 13 12 (.D 15))) (.F 14 15 (.F 15 12 (.F 8 13 (.D 13))))) (.S 14 12 (.S 14 13 (.F 15 8 (.F 13 11 (.D 15))) (.F 14 15 (.F 15 11 (.F 8 13 (.D 13))))) (.F 14 13 (.F 14 15 (.F 15 11 (.F 8 12 (.D 13))))))) (.S 14 11 (.F 14 13 (.F 14 15 (.F 15 8 (.F 8 12 (.D 13))))) (.F 14 12 (.F 14 13 (.F 14 15 (.F 15 8 (.F 8 11 (.D 13)))))))) (.D 9))))))))) (.D 6))) (.F 6 10 (.D 6))) (.D 5)) (.D 5))
theorem ok_c16_nc : G5.checkTree false false 16 (G5.edgesA G5.c5Base) (G5.edgesD G5.c5Base) (G5.edgesA G5.c5NoChord) tree_c16_nc = true := by decide +kernel

def tree_c16_ch : G5.CTree := (.Y 5 10 [11,12,13,14,15] (.Y 7 11 [12,13,14,15] (.Y 8 12 [13,14,15] (.Y 8 13 [14,15] (.Y 10 12 [13] (.Y 10 14 [15] (.S 12 6 (.S 6 9 (.S 15 9 (.S 11 13 (.S 11 14 (.F 13 15 (.D 14)) (.F 11 15 (.F 13 14 (.D 14)))) (.F 11 14 (.F 11 15 (.F 13 14 (.D 13))))) (.F 15 11 (.F 15 13 (.F 15 14 (.F 11 9 (.D 13)))))) (.S 6 11 (.S 15 9 (.S 15 11 (.S 9 13 (.F 13 14 (.D 14)) (.F 9 14 (.F 13 14 (.D 13)))) (.F 15 13 (.F 15 14 (.F 9 11 (.D 13))))) (.F 15 11 (.F 9 13 (.F 9 14 (.F 13 15 (.D 14)))))) (.F 6 15 (.S 9 11 (.S 9 13 (.S 11 14 (.F 13 15 (.F 14 15 (.L 7749265925902770945 17264115773834559780))) (.F 11 15 (.F 13 14 (.F 14 15 (.L 17259611598682137345 7920315188898726180))))) (.S 9 14 (.S 11 13 (.F 13 15 (.F 14 15 (.L 7690140783335777025 15705870371483844900))) (.F 11 15 (.F 13 14 (.F 13 15 (.L 7919708917224514305 15777972837726322980))))) (.F 9 15 (.S 11 13 (.F 13 14 (.F 14 15 (.L 7690140783335777025 11377911198300274980))) (.F 11 14 (.F 13 14 (.F 13 15 (.L 7749265925902770945 11377911198300274980)))))))) (.S 9 13 (.S 9 14 (.S 11 13 (.F 11 15 (.F 14 15 (.L 7690140783335777025 17264115773834559780))) (.F 11 14 (.F 11 15 (.F 13 15 (.L 7749265925902770945 15705870371483844900))))) (.F 9 15 (.S 11 13 (.F 11 14 (.F 14 15 (.L 7690140783335777025 17264115773834559780))) (.F 11 14 (.F 11 15 (.F 13 14 (.L 7749265925902770945 11377911198300274980))))))) (.F 9 14 (.F 9 15 (.S 11 13 (.S 11 14 (.F 13 15 (.L 7690140783335777025 15705870371483844900)) (.F 11 15 (.F 13 14 (.L 7690140783335777025 11377911198300274980)))) (.F 11 14 (.D 11)))))))))) (.S 12 9 (.S 9 6 (.S 15 6 (.S 11 13 (.S 11 14 (.F 13 15 (.D 14)) (.F 11 15 (.F 13 14 (.D 14)))) (.F 11 14 (.F 11 15 (.F 13 14 (.D 13))))) (.F 15 11 (.F 15 13 (.F 15 14 (.F 11 6 (.D 13)))))) (.S 9 11 (.S 15 6 (.S 15 11 (.S 6 13 (.F 13 14 (.D 14)) (.F 6 14 (.F 13 14 (.D 13)))) (.F 15 13 (.F 15 14 (.F 6 11 (.D 13))))) (.F 15 11 (.F 6 13 (.F 6 14 (.F 13 15 (.D 14)))))) (.F 9 15 (.S 6 11 (.S 6 13 (.S 11 14 (.F 13 15 (.F 14 15 (.L 15778482568723768065 17251449331179880740))) (.F 11 15 (.F 13 14 (.F 14 15 (.L 17251167345102627585 11379027200971931940))))) (.S 6 14 (.S 11 13 (.F 13 15 (.F 14 15 (.L 17260727601353794305 15490541876894794020))) (.F 11 15 (.F 13 14 (.F 13 15 (.L 15490259890817540865 11379027200971931940))))) (.F 6 15 (.S 11 13 (.F 13 14 (.F 14 15 (.L 17260727601353794305 7919990903301767460))) (.F 11 14 (.F 13 14 (.F 13 15 (.L 15778482568723768065 7919990903301767460)))))))) (.S 6 13 (.S 6 14 (.S 11 13 (.F 11 15 (.F 14 15 (.L 13153603070916633345 17251449331179880740))) (.F 11 14 (.F 11 15 (.F 13 15 (.L 13432265492571693825 15490541876894794020))))) (.F 6 15 (.S 11 13 (.F 11 14 (.F 14 15 (.L 7690140783335777025 17251449331179880740))) (.F 11 14 (.F 11 15 (.F 13 14 (.L 13432265492571693825 7919990903301767460))))))) (.F 6 14 (.F 6 15 (.S 11 13 (.S 11 14 (.F 13 15 (.L 7690140783335777025 15490541876894794020)) (.F 11 15 (.F 13 14 (.L 13153603070916633345 7919990903301767460)))) (.F 11 14 (.D 11)))))))))) (.S 12 11 (.S 11 6 (.S 15 6 (.S 9 13 (.S 9 14 (.F 13 15 (.D 14)) (.F 9 15 (.F 13 14 (.D 14)))) (.F 9 14 (.F 9 15 (.F 13 14 (.D 13))))) (.F 15 9 (.F 15 13 (.F 15 14 (.F 9 6 (.D 13)))))) (.S 11 9 (.S 15 6 (.S 15 9 (.S 6 13 (.F 13 14 (.D 14)) (.F 6 14 (.F 13 14 (.D 13)))) (.F 15 13 (.F 15 14 (.F 6 9 (.D 13))))) (.F 15 9 (.F 6 13 (.F 6 14 (.F 13 15 (.D 14)))))) (.F 11 15 (.S 6 9 (.S 6 13 (.S 9 14 (.F 13 15 (.F 14 15 (.L 17251167345102627585 15779432645520294180))) (.F 9 15 (.F 13 14 (.F 14 15 (.L 17251167345102627585 13685027921351180580))))) (.S 6 14 (.S 9 13 (.F 13 15 (.F 14 15 (.L 17261107069468231425 13158107246069055780))) (.F 9 15 (.F 13 14 (.F 13 15 (.L 15490259890817540865 13685027921351180580))))) (.F 6 15 (.S 9 13 (.F 13 14 (.F 14 15 (.L 13684457312669091585 7681960996645142820))) (.F 9 14 (.F 13 14 (.F 13 15 (.L 7919708917224514305 15779432645520294180)))))))) (.S 6 13 (.S 6 14 (.S 9 13 (.F 9 15 (.F 14 15 (.L 17251167345102627585 13158107246069055780))) (.F 9 14 (.F 9 15 (.F 13 15 (.L 15490259890817540865 13360769298003427620))))) (.F 6 15 (.S 9 13 (.F 9 14 (.F 14 15 (.L 17251167345102627585 7681960996645142820))) (.F 9 14 (.F 9 15 (.F 13 14 (.L 7919708917224514305 13360769298003427620))))))) (.F 6 14 (.F 6 15 (.S 9 13 (.S 9 14 (.F 13 15 (.L 15490259890817540865 7681960996645142820)) (.F 9 15 (.F 13 14 (.L 7919708917224514305 13158107246069055780)))) (.F 9 14 (.D 9)))))))))) (.F 12 15 (.S 15 6 (.S 15 9 (.S 6 11 (.S 9 13 (.F 14 11 (.F 13 14 (.L 7919708917224514305 14600510371009691940))) (.F 9 14 (.F 13 11 (.F 13 14 (.L 11378456592289842945 7618644588767510820))))) (.S 6 13 (.S 9 11 (.F 14 11 (.F 13 14 (.L 7919708917224514305 14587052211280314660))) (.F 9 14 (.F 11 13 (.F 11 14 (.L 7690140783335777025 14514949745037836580))))) (.F 6 14 (.S 9 11 (.F 13 11 (.F 13 14 (.L 14307783517951042305 7920315188898726180))) (.F 9 13 (.F 11 13 (.F 11 14 (.L 7690140783335777025 14312287693103464740)))))))) (.F 15 11 (.S 6 9 (.S 9 13 (.F 14 11 (.F 13 14 (.L 7749265925902770945 14839208368385589540))) (.F 9 14 (.F 13 11 (.F 13 14 (.L 7690140783335777025 14839208368385589540))))) (.S 6 13 (.S 9 11 (.F 14 9 (.F 13 14 (.L 7919708917224514305 14587052211280314660))) (.F 9 13 (.F 9 14 (.F 11 14 (.L 7749265925902770945 14514949745037836580))))) (.F 6 14 (.S 9 11 (.F 13 9 (.F 13 14 (.L 14307783517951042305 7920315188898726180))) (.F 9 13 (.F 9 14 (.F 11 13 (.L 7690140783335777025 14312287693103464740)))))))))) (.F 15 9 (.F 15 11 (.S 9 6 (.S 6 13 (.F 14 11 (.F 13 14 (.L 13432265492571693825 14839208368385589540))) (.F 6 14 (.F 13 11 (.F 13 14 (.L 13153603070916633345 14839208368385589540))))) (.S 6 11 (.S 6 13 (.F 14 9 (.F 13 14 (.L 11378456592289842945 13360769298003427620))) (.F 6 14 (.F 13 9 (.F 13 14 (.L 14307783517951042305 11379027200971931940))))) (.F 6 13 (.F 6 14 (.S 9 13 (.F 11 14 (.L 13432265492571693825 14312287693103464740)) (.F 9 14 (.F 11 13 (.L 13153603070916633345 14514949745037836580))))))))))))))) (.S 10 6 (.Y 12 14 [15] (.S 14 9 (.S 14 11 (.S 15 6 (.S 9 13 (.F 11 15 (.F 13 15 (.L 15850672104140251905 7826822754730017060))) (.F 9 15 (.F 11 13 (.F 13 15 (.L 15850672104140251905 11294700155709720420))))) (.F 15 9 (.D 15))) (.F 14 15 (.S 15 6 (.S 9 11 (.F 11 13 (.F 13 15 (.L 7618073980085421825 15924331029489287460))) (.F 9 13 (.F 11 13 (.F 11 15 (.L 17273791994203284225 7826822754730017060))))) (.F 15 11 (.F 15 13 (.F 9 6 (.D 11))))))) (.F 14 11 (.F 14 15 (.S 15 6 (.S 9 11 (.F 9 13 (.F 13 15 (.L 15850672104140251905 7826822754730017060))) (.F 9 13 (.F 9 15 (.F 11 13 (.L 17273791994203284225 7826822754730017060))))) (.F 15 9 (.F 15 13 (.F 9 6 (.D 11)))))))) (.S 12 9 (.Y 9 14 [15] (.S 15 6 (.S 11 13 (.S 11 14 (.F 13 15 (.D 14)) (.F 11 15 (.F 13 14 (.D 14)))) (.F 11 14 (.F 11 15 (.F 13 14 (.D 13))))) (.F 15 11 (.F 15 13 (.F 15 14 (.F 11 6 (.D 13)))))) (.F 9 11 (.Y 13 14 [15] (.S 14 6 (.F 15 11 (.F 13 15 (.D 14))) (.F 14 11 (.F 14 15 (.F 13 6 (.D 15))))) (.F 13 6 (.F 13 11 (.D 14)))))) (.F 12 11 (.Y 11 14 [15] (.S 15 6 (.S 9 13 (.S 9 14 (.F 13 15 (.D 14)) (.F 9 15 (.F 13 14 (.D 14)))) (.F 9 14 (.F 9 15 (.F 13 14 (.D 13))))) (.F 15 9 (.F 15 13 (.F 15 14 (.F 9 6 (.D 13)))))) (.F 11 9 (.Y 13 14 [15] (.S 14 6 (.F 15 9 (.F 13 15 (.D 14))) (.F 14 9 (.F 14 15 (.F 13 6 (.D 15))))) (.F 13 6 (.F 13 9 (.D 14))))))))) (.F 10 9 (.Y 12 14 [15] (.S 14 6 (.S 14 11 (.S 15 6 (.F 15 9 (.F 11 13 (.F 13 15 (.L 15490259890817540865 7835939697375346980)))) (.F 15 9 (.F 6 13 (.F 11 15 (.F 13 15 (.L 13153603070916633345 11272076607073845540)))))) (.F 14 15 (.S 15 9 (.S 6 11 (.F 11 13 (.F 13 15 (.L 10860665780494878465 15924281482763338020))) (.F 6 13 (.F 11 13 (.F 11 15 (.L 13153603070916633345 11272076607073845540))))) (.F 15 11 (.F 15 13 (.F 6 9 (.D 11))))))) (.F 14 11 (.F 14 15 (.S 15 6 (.S 6 9 (.F 11 13 (.D 13)) (.F 6 13 (.F 15 9 (.F 11 13 (.L 7749265925902770945 11272076607073845540))))) (.F 15 9 (.F 6 11 (.F 6 13 (.F 13 15 (.L 17260727601353794305 11272076607073845540))))))))) (.S 12 6 (.Y 6 14 [15] (.S 15 9 (.S 11 13 (.S 11 14 (.F 13 15 (.D 14)) (.F 11 15 (.F 13 14 (.D 14)))) (.F 11 14 (.F 11 15 (.F 13 14 (.D 13))))) (.F 15 11 (.F 15 13 (.F 15 14 (.F 11 9 (.D 13)))))) (.F 6 11 (.Y 13 14 [15] (.S 14 9 (.F 15 11 (.F 13 15 (.D 14))) (.F 14 11 (.F 14 15 (.F 13 9 (.D 15))))) (.F 13 9 (.F 13 11 (.D 14)))))) (.F 12 11 (.Y 11 14 [15] (.S 15 6 (.S 15 9 (.S 6 13 (.F 13 14 (.D 14)) (.F 6 14 (.F 13 14 (.D 13)))) (.F 15 13 (.F 15 14 (.F 6 9 (.D 13))))) (.F 15 9 (.F 6 13 (.F 6 14 (.F 13 15 (.D 14)))))) (.F 11 6 (.Y 13 14 [15] (.S 14 6 (.F 15 9 (.F 13 15 (.D 14))) (.F 14 9 (.F 14 15 (.F 13 6 (.D 15))))) (.F 13 6 (.F 13 9 (.D 14)))))))))))) (.Y 10 14 [15] (.S 10 6 (.Y 14 12 [13] (.S 12 9 (.S 13 6 (.S 9 11 (.F 14 15 (.F 15 11 (.F 13 15 (.L 13587067937914168065 17251449331179880740)))) (.F 9 15 (.F 14 11 (.F 15 11 (.F 13 15 (.L 15850672104140251905 11272076607073845540)))))) (.F 13 11 (.F 13 15 (.S 14 11 (.F 15 6 (.F 9 15 (.L 7822318579577594625 15850954090217505060))) (.F 14 15 (.D 15)))))) (.S 12 11 (.S 13 6 (.S 11 9 (.F 14 15 (.F 15 9 (.F 13 15 (.L 17261108032360227585 11272076607073845540)))) (.F 11 15 (.F 14 9 (.F 15 9 (.F 13 15 (.L 13587067937914168065 15707365704697153380)))))) (.F 13 9 (.F 13 15 (.S 14 9 (.F 15 6 (.F 11 15 (.L 7822318579577594625 15707366805161935140))) (.F 14 15 (.D 15)))))) (.F 12 15 (.S 13 6 (.F 15 9 (.F 14 11 (.D 15))) (.F 13 9 (.F 13 11 (.S 14 9 (.F 15 6 (.F 11 15 (.L 7822318579577594625 14537574394138493220))) (.F 14 11 (.F 15 6 (.F 9 15 (.L 14668195731273753345 7826822754730017060))))))))))) (.S 14 9 (.S 14 11 (.Y 6 12 [13] (.S 13 9 (.F 13 15 (.F 12 11 (.D 15))) (.F 13 11 (.F 13 15 (.F 12 9 (.D 15))))) (.F 6 15 (.Y 9 12 [13] (.F 12 15 (.D 13)) (.F 9 15 (.F 12 11 (.F 12 15 (.D 13))))))) (.F 14 15 (.Y 15 12 [13] (.F 15 11 (.F 9 13 (.F 12 6 (.F 11 13 (.L 17259611598682137345 14537574394138493220))))) (.D 15)))) (.F 14 11 (.F 14 15 (.Y 15 12 [13] (.F 15 9 (.F 11 13 (.F 12 6 (.F 9 13 (.L 14668195731273753345 17264115773834559780))))) (.D 15)))))) (.S 10 9 (.Y 14 12 [13] (.S 12 6 (.S 13 9 (.S 6 11 (.F 14 15 (.F 15 11 (.F 13 15 (.L 15778482568723768065 17264115773834559780)))) (.F 6 15 (.F 14 11 (.F 15 11 (.F 13 15 (.L 13440709746151203585 7826822754730017060)))))) (.F 13 11 (.F 13 15 (.S 14 11 (.F 15 6 (.F 9 15 (.L 7822318579577594625 15850112826416857380))) (.F 14 15 (.D 15)))))) (.S 12 11 (.S 13 6 (.S 13 9 (.F 15 6 (.F 11 15 (.D 14))) (.F 13 15 (.S 14 6 (.F 15 9 (.F 11 15 (.L 15490259890817540865 13578064406611263780))) (.F 14 15 (.D 15))))) (.F 13 9 (.F 13 15 (.S 6 11 (.F 6 15 (.F 14 15 (.L 15778482568723768065 7826822754730017060))) (.F 6 14 (.F 6 15 (.F 11 15 (.L 15490259890817540865 7681960996645142820)))))))) (.F 12 15 (.S 13 6 (.S 13 9 (.F 15 6 (.F 11 14 (.D 11))) (.F 13 11 (.S 14 6 (.F 15 9 (.F 11 15 (.L 14307783517951042305 13578064406611263780))) (.F 14 11 (.F 15 6 (.F 9 15 (.L 7690140783335777025 11272076607073845540))))))) (.F 13 9 (.F 13 11 (.F 15 6 (.F 6 11 (.D 14))))))))) (.S 14 6 (.S 14 11 (.Y 6 12 [13] (.S 11 13 (.F 15 9 (.F 12 15 (.D 13))) (.F 11 15 (.F 13 9 (.F 12 15 (.D 13))))) (.F 6 15 (.Y 11 12 [13] (.F 13 9 (.F 12 15 (.D 13))) (.D 11)))) (.F 14 15 (.Y 15 12 [13] (.F 15 11 (.F 6 13 (.F 12 9 (.F 11 13 (.L 17251167345102627585 14321404635748794660))))) (.D 15)))) (.F 14 11 (.F 14 15 (.Y 15 12 [13] (.F 15 6 (.F 11 13 (.F 12 9 (.F 6 13 (.L 7690140783335777025 17251449331179880740))))) (.D 15)))))) (.F 10 15 (.Y 12 14 [15] (.S 12 6 (.S 13 9 (.S 13 11 (.S 14 9 (.F 15 6 (.F 11 15 (.L 13440709746151203585 7826822754730017060))) (.F 14 11 (.F 15 6 (.F 9 15 (.L 12359829342907867905 7826822754730017060))))) (.F 13 15 (.S 14 9 (.F 11 6 (.F 11 15 (.L 12433997999254348545 15705870371483844900))) (.F 14 11 (.F 11 9 (.F 6 15 (.L 12359829342907867905 7826822754730017060))))))) (.F 13 11 (.F 13 15 (.S 14 9 (.F 9 11 (.F 6 15 (.L 7690140783335777025 15705870371483844900))) (.F 14 11 (.F 9 6 (.F 9 15 (.L 12359829342907867905 15924294403605168420)))))))) (.S 12 9 (.S 13 6 (.S 13 11 (.S 14 6 (.F 15 9 (.F 11 15 (.L 12013597525106303745 11272076607073845540))) (.F 14 11 (.F 15 6 (.F 9 15 (.L 7690140783335777025 11272076607073845540))))) (.F 13 15 (.S 14 6 (.F 11 9 (.F 11 15 (.L 13432265492571693825 15490541876894794020))) (.F 14 11 (.F 11 6 (.F 9 15 (.L 15778482568723768065 11272076607073845540))))))) (.F 13 11 (.F 13 15 (.S 14 6 (.F 6 11 (.F 9 15 (.L 12433997999254348545 15490541876894794020))) (.F 14 11 (.F 6 9 (.F 6 15 (.L 7690140783335777025 15924294403605168420)))))))) (.F 12 11 (.S 13 6 (.S 13 9 (.S 14 6 (.F 15 9 (.F 11 15 (.L 12000913563263247105 11272076607073845540))) (.F 14 9 (.F 15 6 (.F 11 15 (.L 13432265492571693825 7826822754730017060))))) (.F 13 15 (.S 14 6 (.F 9 11 (.F 9 15 (.L 12000913563263247105 11272076607073845540))) (.F 14 9 (.F 9 6 (.F 11 15 (.L 13432265492571693825 15924294403605168420))))))) (.F 13 9 (.F 13 15 (.S 14 6 (.F 6 9 (.F 11 15 (.L 12000913563263247105 15924294403605168420))) (.F 14 9 (.F 6 11 (.F 6 15 (.L 15778482568723768065 7826822754730017060))))))))))) (.S 12 6 (.Y 13 14 [15] (.S 12 9 (.F 13 11 (.S 14 6 (.F 15 9 (.F 11 15 (.L 12013597525106303745 11377911198300274980))) (.F 14 9 (.F 15 6 (.F 11 15 (.L 13440709746151203585 7919990903301767460)))))) (.F 12 11 (.F 13 9 (.S 14 6 (.F 15 9 (.F 11 15 (.L 12000913563263247105 11377911198300274980))) (.F 14 11 (.F 15 6 (.F 9 15 (.L 7677456821492720385 11377911198300274980)))))))) (.F 13 9 (.F 12 11 (.D 13)))) (.F 12 9 (.F 12 11 (.Y 13 14 [15] (.F 13 6 (.S 14 9 (.F 15 6 (.F 11 15 (.L 13432265492571693825 7919990903301767460))) (.F 14 11 (.F 15 6 (.F 9 15 (.L 12351385089328358145 7919990903301767460)))))) (.D 13))))))))) (.F 10 6 (.F 10 9 (.Y 12 14 [15] (.S 13 6 (.S 13 11 (.S 12 9 (.F 14 11 (.F 14 15 (.D 15))) (.F 12 15 (.F 14 9 (.F 14 11 (.D 15))))) (.F 13 15 (.S 12 9 (.F 11 14 (.F 11 15 (.D 14))) (.F 12 11 (.F 14 9 (.F 11 15 (.D 14))))))) (.S 13 9 (.S 13 11 (.S 12 6 (.F 14 11 (.F 14 15 (.D 15))) (.F 12 15 (.F 14 6 (.F 14 11 (.D 15))))) (.F 13 15 (.S 12 6 (.F 11 14 (.F 11 15 (.D 14))) (.F 12 11 (.F 14 6 (.F 11 15 (.D 14))))))) (.F 13 11 (.F 13 15 (.S 12 6 (.F 15 9 (.F 11 14 (.D 14))) (.F 12 9 (.F 15 6 (.F 11 14 (.D 14))))))))) (.S 12 6 (.F 12 11 (.Y 13 14 [15] (.S 13 9 (.F 14 11 (.F 14 15 (.D 15))) (.F 13 15 (.F 14 9 (.F 14 11 (.D 15))))) (.D 13))) (.F 12 9 (.F 12 11 (.Y 13 14 [15] (.S 13 6 (.F 14 11 (.F 14 15 (.D 15))) (.F 13 15 (.F 14 6 (.F 14 11 (.D 15))))) (.D 13)))))))))) (.S 8 6 (.Y 10 13 [14,15] (.Y 10 14 [15] (.Y 12 13 [14] (.S 12 9 (.S 13 11 (.S 9 14 (.F 15 6 (.F 11 15 (.F 14 15 (.L 17279596291896713985 7690422769413030180)))) (.F 9 15 (.F 14 6 (.F 11 15 (.F 14 15 (.L 17279596291896713985 13162330401511866660)))))) (.F 13 15 (.F 15 6 (.F 14 9 (.F 11 14 (.F 11 15 (.L 13388627636115425025 7757993256498004260))))))) (.S 12 11 (.S 13 9 (.S 9 6 (.F 14 11 (.F 14 15 (.D 15))) (.F 9 15 (.S 6 14 (.F 15 11 (.F 14 15 (.L 17270122898098037505 10866471165650567460))) (.F 6 15 (.F 14 11 (.F 14 15 (.L 17279596291896713985 7681960996645142820))))))) (.F 13 15 (.F 15 6 (.F 14 9 (.F 14 11 (.F 9 15 (.L 15779432520950031105 7623879365241110820))))))) (.F 12 15 (.S 13 9 (.F 15 11 (.F 15 14 (.F 14 6 (.F 9 11 (.L 13460694439365780225 14312287693103464740))))) (.F 13 11 (.F 15 9 (.F 15 14 (.F 14 6 (.F 9 11 (.L 14609640109926589185 10866471165650567460)))))))))) (.S 12 9 (.S 12 11 (.Y 6 13 [14] (.S 14 9 (.F 14 15 (.F 13 11 (.D 15))) (.F 14 11 (.F 14 15 (.F 13 9 (.D 15))))) (.F 6 15 (.Y 9 13 [14] (.F 13 15 (.D 14)) (.F 9 15 (.F 13 11 (.F 13 15 (.D 14))))))) (.F 12 15 (.Y 15 13 [14] (.F 15 11 (.F 9 14 (.F 13 6 (.F 11 14 (.L 13432265492571693825 15850952989752723300))))) (.D 15)))) (.F 12 11 (.F 12 15 (.Y 15 13 [14] (.F 15 9 (.F 11 14 (.F 13 6 (.F 9 14 (.L 15779432520950031105 14514949745037836580))))) (.D 15)))))) (.S 10 6 (.S 14 9 (.S 14 11 (.S 9 12 (.S 11 13 (.F 14 15 (.F 12 13 (.D 15))) (.F 11 15 (.F 14 13 (.F 12 15 (.D 13))))) (.S 9 13 (.S 11 12 (.F 14 15 (.F 12 13 (.D 15))) (.F 11 15 (.F 14 12 (.D 12)))) (.F 9 15 (.F 15 12 (.F 14 13 (.F 11 12 (.D 13))))))) (.S 14 12 (.S 14 13 (.S 9 11 (.F 11 15 (.F 12 15 (.D 13))) (.F 9 15 (.F 12 11 (.F 11 15 (.D 13))))) (.F 14 15 (.F 15 11 (.F 9 13 (.F 11 13 (.D 12)))))) (.F 14 13 (.F 14 15 (.F 15 11 (.F 9 12 (.F 11 12 (.D 13)))))))) (.S 14 11 (.S 14 12 (.S 14 13 (.S 11 9 (.F 9 15 (.F 12 15 (.D 13))) (.F 11 15 (.F 12 9 (.F 9 15 (.D 13))))) (.F 14 15 (.F 15 9 (.F 9 13 (.F 11 13 (.D 12)))))) (.F 14 13 (.F 14 15 (.F 15 9 (.F 9 12 (.F 11 12 (.D 13))))))) (.F 14 12 (.F 14 13 (.F 14 15 (.F 15 9 (.F 9 11 (.F 12 11 (.D 13))))))))) (.S 10 9 (.Y 12 14 [15] (.S 14 9 (.S 14 11 (.S 12 13 (.F 13 15 (.F 15 6 (.F 11 15 (.L 13596082803651977985 7623879365241110820)))) (.F 12 15 (.D 15))) (.F 14 15 (.S 12 11 (.F 11 13 (.F 15 6 (.F 13 15 (.L 15924294279034905345 7614405971442434340)))) (.F 12 13 (.F 13 11 (.F 15 6 (.F 11 15 (.L 13596082803651977985 7623879365241110820)))))))) (.S 14 11 (.S 14 13 (.S 12 9 (.F 15 6 (.F 11 15 (.D 13))) (.F 12 15 (.F 13 6 (.F 11 9 (.D 15))))) (.F 14 15 (.S 12 9 (.F 15 6 (.F 11 13 (.D 13))) (.F 12 13 (.D 13))))) (.F 14 13 (.F 14 15 (.S 12 9 (.F 15 6 (.F 11 13 (.D 11))) (.F 12 11 (.F 11 9 (.F 13 6 (.D 15))))))))) (.S 12 9 (.F 12 11 (.Y 6 14 [15] (.F 15 11 (.F 13 14 (.F 13 15 (.D 14)))) (.F 6 13 (.F 14 11 (.F 14 13 (.F 14 15 (.D 15))))))) (.F 12 11 (.F 12 13 (.Y 13 14 [15] (.F 14 6 (.F 14 15 (.F 15 9 (.F 11 15 (.L 17270122898098037505 10866471165650567460))))) (.D 13)))))) (.F 10 12 (.Y 12 14 [15] (.S 14 9 (.S 14 11 (.S 15 6 (.S 9 13 (.F 11 15 (.F 13 15 (.L 15851241625360081665 7826822754730017060))) (.F 9 15 (.F 11 13 (.F 13 15 (.L 15924294279034905345 7618644588767510820))))) (.F 15 9 (.D 15))) (.F 14 15 (.S 15 6 (.S 9 11 (.F 11 13 (.F 13 15 (.L 15924294279034905345 7618644588767510820))) (.F 9 13 (.F 11 13 (.F 11 15 (.L 17274361515423113985 7826822754730017060))))) (.F 15 11 (.F 15 13 (.F 9 6 (.D 11))))))) (.F 14 11 (.F 14 15 (.S 15 6 (.S 9 11 (.F 9 13 (.F 13 15 (.L 15851241625360081665 7826822754730017060))) (.F 9 13 (.F 9 15 (.F 11 13 (.L 17274361515423113985 7826822754730017060))))) (.F 15 9 (.F 15 13 (.F 9 6 (.D 11)))))))) (.S 12 9 (.Y 9 14 [15] (.S 15 6 (.S 11 13 (.S 11 14 (.F 13 15 (.D 14)) (.F 11 15 (.F 13 14 (.D 14)))) (.F 11 14 (.F 11 15 (.F 13 14 (.D 13))))) (.F 15 11 (.F 15 13 (.F 15 14 (.F 11 6 (.D 13)))))) (.F 9 11 (.Y 13 14 [15] (.S 14 6 (.F 15 11 (.F 13 15 (.D 14))) (.F 14 11 (.F 14 15 (.F 13 6 (.D 15))))) (.F 13 6 (.F 13 11 (.D 14)))))) (.F 12 11 (.Y 11 14 [15] (.S 15 6 (.S 9 13 (.S 9 14 (.F 13 15 (.D 14)) (.F 9 15 (.F 13 14 (.D 14)))) (.F 9 14 (.F 9 15 (.F 13 14 (.D 13))))) (.F 15 9 (.F 15 13 (.F 15 14 (.F 9 6 (.D 13)))))) (.F 11 9 (.Y 13 14 [15] (.S 14 6 (.F 15 9 (.F 13 15 (.D 14))) (.F 14 9 (.F 14 15 (.F 13 6 (.D 15))))) (.F 13 6 (.F 13 9 (.D 14))))))))))))) (.S 10 6 (.F 10 9 (.Y 11 13 [14,15] (.Y 13 14 [15] (.S 14 9 (.S 11 12 (.F 12 15 (.D 13)) (.F 11 15 (.F 13 12 (.D 12)))) (.F 14 12 (.F 14 15 (.F 11 9 (.D 12))))) (.F 13 9 (.F 13 12 (.F 14 11 (.F 12 15 (.D 14)))))) (.F 11 9 (.F 11 12 (.F 13 12 (.F 13 14 (.F 13 15 (.D 14)))))))) (.F 10 9 (.F 10 12 (.Y 12 13 [14,15] (.Y 13 14 [15] (.S 13 11 (.S 14 6 (.F 15 9 (.F 11 15 (.D 14))) (.F 14 9 (.F 14 15 (.F 11 6 (.D 15))))) (.F 13 15 (.Y 11 14 [15] (.F 15 6 (.F 11 9 (.D 14))) (.F 11 6 (.F 11 9 (.D 14)))))) (.D 13)) (.F 12 11 (.Y 11 13 [14,15] (.Y 13 14 [15] (.S 14 6 (.F 15 9 (.F 13 15 (.D 14))) (.F 14 9 (.F 14 15 (.F 13 6 (.D 15))))) (.F 13 6 (.F 13 9 (.D 14)))) (.D 11)))))))) (.S 8 10 (.Y 10 13 [14,15] (.Y 12 14 [15] (.S 12 6 (.S 14 9 (.S 6 11 (.S 14 13 (.F 15 9 (.F 13 11 (.D 15))) (.F 14 15 (.F 15 11 (.F 9 13 (.D 13))))) (.S 6 13 (.S 14 11 (.F 15 9 (.F 11 13 (.D 15))) (.F 14 15 (.F 15 11 (.F 9 13 (.D 11))))) (.F 6 15 (.S 14 11 (.S 9 13 (.F 11 15 (.F 13 15 (.L 15850111344653705985 7826822754730017060))) (.F 9 15 (.F 11 13 (.F 13 15 (.L 7835938215612195585 15705870371483844900))))) (.F 14 13 (.S 9 11 (.F 11 15 (.F 13 15 (.L 7919708917224514305 13377658896100917540))) (.F 9 15 (.F 11 13 (.F 11 15 (.L 7835938215612195585 11377911198300274980)))))))))) (.S 14 11 (.S 14 13 (.S 6 9 (.F 15 9 (.F 11 15 (.D 13))) (.F 6 15 (.S 9 11 (.F 9 15 (.F 13 15 (.L 7757711270420751105 11377911198300274980))) (.F 9 13 (.F 9 15 (.F 11 15 (.L 13683897516074541825 7826822754730017060))))))) (.F 14 15 (.F 15 9 (.F 11 13 (.D 15))))) (.F 14 13 (.F 14 15 (.F 15 9 (.F 13 11 (.D 15))))))) (.S 12 9 (.S 14 6 (.S 6 11 (.S 14 13 (.F 13 15 (.F 15 9 (.F 11 15 (.L 15490259890817540865 11290082207842992420)))) (.F 14 15 (.D 15))) (.S 6 13 (.S 14 11 (.F 11 15 (.F 15 9 (.F 13 15 (.L 13578062924848112385 15490541876894794020)))) (.F 14 15 (.D 15))) (.F 6 15 (.S 14 11 (.F 11 13 (.F 15 9 (.F 13 15 (.L 7835938215612195585 15490541876894794020)))) (.F 14 13 (.F 13 11 (.F 15 9 (.F 11 15 (.L 13162048415434613505 7919990903301767460))))))))) (.S 14 11 (.S 14 13 (.S 9 6 (.F 15 6 (.F 11 15 (.D 13))) (.F 9 15 (.S 6 11 (.F 6 15 (.F 13 15 (.L 15924280001000186625 7919990903301767460))) (.F 6 13 (.F 6 15 (.F 11 15 (.L 13578062924848112385 7919990903301767460))))))) (.F 14 15 (.F 15 6 (.F 11 13 (.D 15))))) (.F 14 13 (.F 14 15 (.F 15 6 (.F 13 11 (.D 15))))))) (.S 12 11 (.S 14 6 (.S 6 9 (.S 14 13 (.F 13 15 (.F 15 9 (.F 11 15 (.L 13162048415434613505 15924294403605168420)))) (.F 14 15 (.D 15))) (.S 6 13 (.S 14 9 (.F 9 15 (.F 15 11 (.F 13 15 (.L 15491195565009085185 11272076607073845540)))) (.F 14 15 (.D 15))) (.F 6 15 (.S 14 9 (.F 9 13 (.F 15 11 (.F 13 15 (.L 15491195565009085185 7826822754730017060)))) (.F 14 13 (.F 13 9 (.F 15 9 (.F 11 15 (.L 13162048415434613505 7826822754730017060))))))))) (.S 14 9 (.S 14 13 (.S 9 6 (.F 13 15 (.F 15 6 (.F 11 15 (.L 7920644591416058625 15924294403605168420)))) (.F 9 15 (.F 13 6 (.F 15 6 (.F 11 15 (.L 7920644591416058625 11272076607073845540)))))) (.F 14 15 (.F 15 6 (.F 9 13 (.D 15))))) (.F 14 13 (.F 14 15 (.F 15 6 (.F 13 9 (.D 15))))))) (.F 12 15 (.S 14 6 (.S 15 9 (.S 14 11 (.F 15 13 (.S 6 9 (.F 11 13 (.L 14321403153985643265 15924294403605168420)) (.F 6 13 (.F 9 11 (.L 11198453344716932865 14316835134143234340))))) (.F 14 13 (.F 15 11 (.S 6 9 (.F 11 13 (.L 13162048415434613505 14839208368385589540)) (.F 6 11 (.F 9 13 (.L 13157536637386966785 11290082207842992420))))))) (.F 15 11 (.F 15 13 (.F 14 9 (.S 6 11 (.F 9 13 (.L 15924280001000186625 14312287693103464740)) (.F 6 13 (.F 9 11 (.L 13162048415434613505 14514949745037836580)))))))) (.S 14 9 (.S 14 11 (.F 15 6 (.F 15 13 (.S 6 9 (.F 11 13 (.L 7757711270420751105 15924294403605168420)) (.F 6 11 (.F 9 13 (.L 7753199492373104385 14532955345806983460)))))) (.F 14 13 (.F 15 6 (.F 15 11 (.S 6 9 (.F 11 13 (.L 7835938215612195585 14839208368385589540)) (.F 6 13 (.F 9 11 (.L 13360198689321338625 7831370195769786660)))))))) (.F 14 11 (.F 14 13 (.F 15 6 (.F 15 9 (.S 6 11 (.F 9 13 (.L 14839193965780607745 7826822754730017060)) (.F 6 13 (.F 9 11 (.L 7757711270420751105 11272076607073845540)))))))))))))) (.S 12 6 (.S 12 9 (.S 14 6 (.S 14 11 (.S 14 13 (.F 15 9 (.F 11 15 (.D 13))) (.F 14 15 (.F 15 9 (.F 11 13 (.D 13))))) (.F 14 13 (.F 14 15 (.F 15 9 (.F 11 13 (.D 11)))))) (.S 14 9 (.S 14 11 (.S 14 13 (.F 15 6 (.F 11 15 (.D 13))) (.F 14 15 (.F 15 6 (.F 11 13 (.D 13))))) (.F 14 13 (.F 14 15 (.F 15 6 (.F 11 13 (.D 11)))))) (.F 14 11 (.F 14 13 (.F 14 15 (.F 15 6 (.F 11 9 (.D 13)))))))) (.F 12 11 (.S 14 6 (.S 14 9 (.S 14 13 (.F 15 9 (.F 13 11 (.D 15))) (.F 14 15 (.F 15 11 (.F 9 13 (.D 13))))) (.F 14 13 (.F 14 15 (.F 15 9 (.F 9 11 (.D 13)))))) (.S 14 9 (.S 14 11 (.S 14 13 (.F 15 6 (.F 9 15 (.D 13))) (.F 14 15 (.F 15 6 (.F 9 13 (.D 13))))) (.F 14 13 (.F 14 15 (.F 15 6 (.F 9 11 (.D 13)))))) (.F 14 11 (.F 14 13 (.F 14 15 (.F 15 6 (.F 9 13 (.D 9)))))))))) (.F 12 9 (.F 12 11 (.S 14 6 (.S 14 9 (.S 14 13 (.F 15 6 (.F 13 11 (.D 15))) (.F 14 15 (.F 15 11 (.F 6 13 (.D 13))))) (.S 14 11 (.S 14 13 (.F 15 6 (.F 13 9 (.D 15))) (.F 14 15 (.F 15 9 (.F 6 13 (.D 13))))) (.F 14 13 (.F 14 15 (.F 15 9 (.F 6 11 (.D 13))))))) (.S 14 9 (.F 14 13 (.F 14 15 (.F 15 6 (.F 6 11 (.D 13))))) (.F 14 11 (.F 14 13 (.F 14 15 (.F 15 6 (.F 6 9 (.D 13)))))))))))) (.S 10 6 (.Y 12 13 [14,15] (.Y 12 14 [15] (.Y 15 13 [14] (.S 14 6 (.F 15 9 (.F 13 11 (.F 9 14 (.D 11)))) (.F 14 9 (.F 14 11 (.F 13 6 (.F 9 15 (.D 11)))))) (.F 15 6 (.F 13 9 (.F 13 11 (.F 9 15 (.D 11)))))) (.S 12 9 (.Y 13 14 [15] (.S 14 6 (.S 9 11 (.F 13 15 (.F 14 11 (.D 15))) (.F 9 15 (.F 13 11 (.F 11 15 (.D 14))))) (.F 14 11 (.F 14 15 (.F 13 6 (.F 11 9 (.D 15)))))) (.F 13 6 (.F 13 11 (.F 14 9 (.F 14 11 (.F 14 15 (.D 15))))))) (.F 12 11 (.Y 13 14 [15] (.S 14 6 (.S 11 9 (.F 13 15 (.F 14 9 (.D 15))) (.F 11 15 (.F 13 9 (.F 9 15 (.D 14))))) (.F 14 9 (.F 14 15 (.F 13 6 (.F 9 11 (.D 15)))))) (.F 13 6 (.F 13 9 (.F 14 9 (.F 14 11 (.F 14 15 (.D 15)))))))))) (.F 12 9 (.F 12 11 (.Y 9 13 [14,15] (.Y 13 14 [15] (.S 13 6 (.F 14 11 (.F 14 15 (.D 15))) (.F 13 15 (.F 14 6 (.F 14 11 (.D 15))))) (.D 13)) (.F 9 6 (.F 13 11 (.F 13 14 (.F 13 15 (.D 14))))))))) (.F 10 9 (.Y 12 13 [14,15] (.Y 12 14 [15] (.Y 15 13 [14] (.S 14 6 (.S 13 9 (.F 14 11 (.F 6 15 (.D 11))) (.F 13 11 (.F 14 9 (.F 11 6 (.D 15))))) (.F 14 9 (.F 14 11 (.F 13 6 (.F 6 11 (.D 15)))))) (.F 15 6 (.F 15 9 (.F 13 6 (.F 13 11 (.D 11)))))) (.S 12 6 (.Y 13 14 [15] (.S 14 9 (.S 6 11 (.F 13 15 (.F 14 11 (.D 15))) (.F 6 15 (.F 13 11 (.F 11 15 (.D 14))))) (.F 14 11 (.F 14 15 (.F 13 9 (.F 11 6 (.D 15)))))) (.F 13 9 (.F 13 11 (.F 14 6 (.F 14 11 (.F 14 15 (.D 15))))))) (.F 12 11 (.Y 13 14 [15] (.S 14 6 (.S 13 9 (.F 14 15 (.F 6 11 (.D 15))) (.F 13 15 (.F 14 9 (.F 6 11 (.D 15))))) (.F 14 9 (.F 14 15 (.F 13 6 (.D 6))))) (.F 13 6 (.F 13 9 (.F 14 6 (.F 14 11 (.F 14 15 (.D 15)))))))))) (.F 12 6 (.F 12 11 (.Y 6 13 [14,15] (.Y 13 14 [15] (.S 13 9 (.F 14 11 (.F 14 15 (.D 15))) (.F 13 15 (.F 14 9 (.F 14 11 (.D 15))))) (.D 13)) (.F 6 9 (.F 13 11 (.F 13 14 (.F 13 15 (.D 14)))))))))))) (.F 8 11 (.Y 11 13 [14,15] (.Y 12 14 [15] (.S 12 6 (.S 14 9 (.S 6 10 (.S 14 13 (.F 15 9 (.F 13 10 (.D 15))) (.F 14 15 (.F 15 10 (.F 9 13 (.D 13))))) (.S 6 13 (.S 14 10 (.F 15 9 (.F 10 13 (.D 15))) (.F 14 15 (.F 15 10 (.F 9 13 (.D 10))))) (.F 6 15 (.S 14 10 (.S 9 13 (.F 10 15 (.F 13 15 (.L 15777954798864245505 7826822754730017060))) (.F 9 15 (.F 10 13 (.F 13 15 (.L 7831352156907709185 15705870371483844900))))) (.F 14 13 (.S 9 10 (.F 10 15 (.F 13 15 (.L 7919708917224514305 12229208005772607780))) (.F 9 15 (.F 10 13 (.F 10 15 (.L 7831352156907709185 11377911198300274980)))))))))) (.S 14 10 (.S 14 13 (.S 6 9 (.F 15 9 (.F 10 15 (.D 13))) (.F 6 15 (.S 9 10 (.F 9 15 (.F 13 15 (.L 7690140783335777025 11377911198300274980))) (.F 9 13 (.F 9 15 (.F 10 15 (.L 12530860567041745665 7826822754730017060))))))) (.F 14 15 (.F 15 9 (.F 10 13 (.D 15))))) (.F 14 13 (.F 14 15 (.F 15 9 (.F 13 10 (.D 15))))))) (.S 12 9 (.S 14 6 (.S 6 10 (.S 14 13 (.F 13 15 (.F 15 9 (.F 10 15 (.L 15490259890817540865 11294701256174502180)))) (.F 14 15 (.D 15))) (.S 6 13 (.S 14 10 (.F 10 15 (.F 15 9 (.F 13 15 (.L 12425025975815316225 15490541876894794020)))) (.F 14 15 (.D 15))) (.F 6 15 (.S 14 10 (.F 10 13 (.F 15 9 (.F 13 15 (.L 7831352156907709185 15490541876894794020)))) (.F 14 13 (.F 13 10 (.F 15 9 (.F 10 15 (.L 12013597525106303745 7919990903301767460))))))))) (.S 14 10 (.S 14 13 (.S 9 6 (.F 15 6 (.F 10 15 (.D 13))) (.F 9 15 (.S 6 10 (.F 6 15 (.F 13 15 (.L 15924312990627209985 7919990903301767460))) (.F 6 13 (.F 6 15 (.F 10 15 (.L 12425025975815316225 7919990903301767460))))))) (.F 14 15 (.F 15 6 (.F 10 13 (.D 15))))) (.F 14 13 (.F 14 15 (.F 15 6 (.F 13 10 (.D 15))))))) (.S 12 10 (.S 14 6 (.S 6 9 (.S 14 13 (.F 13 15 (.F 15 9 (.F 10 15 (.L 12013597525106303745 15924294403605168420)))) (.F 14 15 (.D 15))) (.S 6 13 (.S 14 9 (.F 9 15 (.F 15 10 (.F 13 15 (.L 15490848123629675265 11272076607073845540)))) (.F 14 15 (.D 15))) (.F 6 15 (.S 14 9 (.F 9 13 (.F 15 10 (.F 13 15 (.L 15490848123629675265 7826822754730017060)))) (.F 14 13 (.F 13 9 (.F 15 9 (.F 10 15 (.L 12013597525106303745 7826822754730017060))))))))) (.S 14 9 (.S 14 13 (.S 9 6 (.F 13 15 (.F 15 6 (.F 10 15 (.L 7920297150036648705 15924294403605168420)))) (.F 9 15 (.F 13 6 (.F 15 6 (.F 10 15 (.L 7920297150036648705 11272076607073845540)))))) (.F 14 15 (.F 15 6 (.F 9 13 (.D 15))))) (.F 14 13 (.F 14 15 (.F 15 6 (.F 13 9 (.D 15))))))) (.F 12 15 (.S 14 6 (.S 15 9 (.S 14 10 (.F 15 13 (.S 6 9 (.F 10 13 (.L 14316817095281156865 15924294403605168420)) (.F 6 13 (.F 9 10 (.L 11272094231203890945 14321404635748794660))))) (.F 14 13 (.F 15 10 (.S 6 9 (.F 10 13 (.L 12013597525106303745 14839208368385589540)) (.F 6 10 (.F 9 13 (.L 14312305317233510145 11294701256174502180))))))) (.F 15 10 (.F 15 13 (.F 14 9 (.S 6 10 (.F 9 13 (.L 15924312990627209985 14312287693103464740)) (.F 6 13 (.F 9 10 (.L 12013597525106303745 14514949745037836580)))))))) (.S 14 9 (.S 14 10 (.F 15 6 (.F 15 13 (.S 6 9 (.F 10 13 (.L 7690140783335777025 15924294403605168420)) (.F 6 10 (.F 9 13 (.L 7826840378860062465 14537574394138493220)))))) (.F 14 13 (.F 15 6 (.F 15 10 (.S 6 9 (.F 10 13 (.L 7831352156907709185 14839208368385589540)) (.F 6 13 (.F 9 10 (.L 14514967369167881985 7835939697375346980)))))))) (.F 14 10 (.F 14 13 (.F 15 6 (.F 15 9 (.S 6 10 (.F 9 13 (.L 14839226955407631105 7826822754730017060)) (.F 6 13 (.F 9 10 (.L 7690140783335777025 11272076607073845540)))))))))))))) (.S 12 6 (.S 12 9 (.S 14 6 (.S 14 10 (.S 14 13 (.F 15 9 (.F 10 15 (.D 13))) (.F 14 15 (.F 15 9 (.F 10 13 (.D 13))))) (.F 14 13 (.F 14 15 (.F 15 9 (.F 10 13 (.D 10)))))) (.S 14 9 (.S 14 10 (.S 14 13 (.F 15 6 (.F 10 15 (.D 13))) (.F 14 15 (.F 15 6 (.F 10 13 (.D 13))))) (.F 14 13 (.F 14 15 (.F 15 6 (.F 10 13 (.D 10)))))) (.F 14 10 (.F 14 13 (.F 14 15 (.F 15 6 (.F 10 9 (.D 13)))))))) (.F 12 10 (.S 14 6 (.S 14 9 (.S 14 13 (.F 15 9 (.F 13 10 (.D 15))) (.F 14 15 (.F 15 10 (.F 9 13 (.D 13))))) (.F 14 13 (.F 14 15 (.F 15 9 (.F 9 10 (.D 13)))))) (.S 14 9 (.S 14 10 (.S 14 13 (.F 15 6 (.F 9 15 (.D 13))) (.F 14 15 (.F 15 6 (.F 9 13 (.D 13))))) (.F 14 13 (.F 14 15 (.F 15 6 (.F 9 10 (.D 13)))))) (.F 14 10 (.F 14 13 (.F 14 15 (.F 15 6 (.F 9 13 (.D 9)))))))))) (.F 12 9 (.F 12 10 (.S 14 6 (.S 14 9 (.S 14 13 (.F 15 6 (.F 13 10 (.D 15))) (.F 14 15 (.F 15 10 (.F 6 13 (.D 13))))) (.S 14 10 (.S 14 13 (.F 15 6 (.F 13 9 (.D 15))) (.F 14 15 (.F 15 9 (.F 6 13 (.D 13))))) (.F 14 13 (.F 14 15 (.F 15 9 (.F 6 10 (.D 13))))))) (.S 14 9 (.F 14 13 (.F 14 15 (.F 15 6 (.F 6 10 (.D 13))))) (.F 14 10 (.F 14 13 (.F 14 15 (.F 15 6 (.F 6 9 (.D 13)))))))))))) (.S 11 6 (.Y 12 13 [14,15] (.Y 12 14 [15] (.Y 15 13 [14] (.S 14 6 (.F 15 9 (.F 13 10 (.F 9 14 (.D 10)))) (.F 14 9 (.F 14 10 (.F 13 6 (.F 9 15 (.D 10)))))) (.F 15 6 (.F 13 9 (.F 13 10 (.F 9 15 (.D 10)))))) (.S 12 9 (.Y 13 14 [15] (.S 14 6 (.S 9 10 (.F 13 15 (.F 14 10 (.D 15))) (.F 9 15 (.F 13 10 (.F 10 15 (.D 14))))) (.F 14 10 (.F 14 15 (.F 13 6 (.F 10 9 (.D 15)))))) (.F 13 6 (.F 13 10 (.F 14 9 (.F 14 10 (.F 14 15 (.D 15))))))) (.F 12 10 (.Y 13 14 [15] (.S 14 6 (.S 10 9 (.F 13 15 (.F 14 9 (.D 15))) (.F 10 15 (.F 13 9 (.F 9 15 (.D 14))))) (.F 14 9 (.F 14 15 (.F 13 6 (.F 9 10 (.D 15)))))) (.F 13 6 (.F 13 9 (.F 14 9 (.F 14 10 (.F 14 15 (.D 15)))))))))) (.F 12 9 (.F 12 10 (.Y 9 13 [14,15] (.Y 13 14 [15] (.S 13 6 (.F 14 10 (.F 14 15 (.D 15))) (.F 13 15 (.F 14 6 (.F 14 10 (.D 15))))) (.D 13)) (.F 9 6 (.F 13 10 (.F 13 14 (.F 13 15 (.D 14))))))))) (.F 11 9 (.Y 12 13 [14,15] (.Y 12 14 [15] (.Y 15 13 [14] (.S 14 6 (.S 13 9 (.F 14 10 (.F 6 15 (.D 10))) (.F 13 10 (.F 14 9 (.F 10 6 (.D 15))))) (.F 14 9 (.F 14 10 (.F 13 6 (.F 6 10 (.D 15)))))) (.F 15 6 (.F 15 9 (.F 13 6 (.F 13 10 (.D 10)))))) (.S 12 6 (.Y 13 14 [15] (.S 14 9 (.S 6 10 (.F 13 15 (.F 14 10 (.D 15))) (.F 6 15 (.F 13 10 (.F 10 15 (.D 14))))) (.F 14 10 (.F 14 15 (.F 13 9 (.F 10 6 (.D 15)))))) (.F 13 9 (.F 13 10 (.F 14 6 (.F 14 10 (.F 14 15 (.D 15))))))) (.F 12 10 (.Y 13 14 [15] (.S 14 6 (.S 13 9 (.F 14 15 (.F 6 10 (.D 15))) (.F 13 15 (.F 14 9 (.F 6 10 (.D 15))))) (.F 14 9 (.F 14 15 (.F 13 6 (.D 6))))) (.F 13 6 (.F 13 9 (.F 14 6 (.F 14 10 (.F 14 15 (.D 15)))))))))) (.F 12 6 (.F 12 10 (.Y 6 13 [14,15] (.Y 13 14 [15] (.S 13 9 (.F 14 10 (.F 14 15 (.D 15))) (.F 13 15 (.F 14 9 (.F 14 10 (.D 15))))) (.D 13)) (.F 6 9 (.F 13 10 (.F 13 14 (.F 13 15 (.D 14)))))))))))))))) (.S 8 6 (.S 8 10 (.Y 10 12 [13,14,15] (.Y 12 13 [14,15] (.Y 12 14 [15] (.Y 15 13 [14] (.S 14 6 (.F 15 9 (.F 13 11 (.F 9 14 (.D 11)))) (.F 14 9 (.F 14 11 (.F 13 6 (.F 9 15 (.D 11)))))) (.F 15 6 (.F 13 9 (.F 13 11 (.F 9 15 (.D 11)))))) (.S 12 9 (.Y 13 14 [15] (.S 14 6 (.S 9 11 (.F 13 15 (.F 14 11 (.D 15))) (.F 9 15 (.F 13 11 (.F 11 15 (.D 14))))) (.F 14 11 (.F 14 15 (.F 13 6 (.F 11 9 (.D 15)))))) (.F 13 6 (.F 13 11 (.F 14 9 (.F 14 11 (.F 14 15 (.D 15))))))) (.F 12 11 (.Y 13 14 [15] (.S 14 6 (.S 11 9 (.F 13 15 (.F 14 9 (.D 15))) (.F 11 15 (.F 13 9 (.F 9 15 (.D 14))))) (.F 14 9 (.F 14 15 (.F 13 6 (.F 9 11 (.D 15)))))) (.F 13 6 (.F 13 9 (.F 14 9 (.F 14 11 (.F 14 15 (.D 15)))))))))) (.F 12 9 (.F 12 11 (.Y 9 13 [14,15] (.Y 13 14 [15] (.S 13 6 (.F 14 11 (.F 14 15 (.D 15))) (.F 13 15 (.F 14 6 (.F 14 11 (.D 15))))) (.D 13)) (.F 9 6 (.F 13 11 (.F 13 14 (.F 13 15 (.D 14))))))))) (.F 10 9 (.Y 6 12 [13,14,15] (.Y 11 13 [14,15] (.Y 13 14 [15] (.S 14 9 (.S 11 12 (.F 12 15 (.D 13)) (.F 11 15 (.F 13 12 (.D 12)))) (.F 14 12 (.F 14 15 (.F 11 9 (.D 12))))) (.F 13 9 (.F 13 12 (.F 14 11 (.F 12 15 (.D 14)))))) (.F 11 9 (.F 11 12 (.F 13 12 (.F 13 14 (.F 13 15 (.D 14))))))) (.F 6 11 (.Y 12 13 [14,15] (.Y 12 14 [15] (.Y 15 13 [14] (.F 14 9 (.F 12 11 (.D 13))) (.F 13 9 (.F 13 11 (.F 12 15 (.D 14))))) (.F 12 9 (.F 12 11 (.F 13 14 (.F 13 15 (.D 14)))))) (.D 12)))))) (.F 8 11 (.Y 10 12 [13,14,15] (.Y 10 13 [14,15] (.Y 12 14 [15] (.S 13 6 (.S 13 9 (.S 12 11 (.F 14 9 (.F 14 15 (.D 15))) (.F 12 15 (.F 14 9 (.F 14 11 (.D 15))))) (.F 13 15 (.S 12 9 (.F 14 11 (.F 9 15 (.D 14))) (.F 12 11 (.F 9 14 (.F 9 15 (.D 14))))))) (.S 13 9 (.S 13 11 (.S 12 6 (.F 14 9 (.F 14 15 (.D 15))) (.F 12 15 (.F 14 6 (.F 14 9 (.D 15))))) (.F 13 15 (.S 12 6 (.F 15 11 (.F 9 14 (.D 14))) (.F 12 11 (.F 15 6 (.F 9 14 (.D 14))))))) (.F 13 11 (.F 13 15 (.S 12 6 (.F 9 14 (.F 9 15 (.D 14))) (.F 12 9 (.F 14 6 (.F 9 15 (.D 14))))))))) (.S 12 6 (.F 12 9 (.Y 13 14 [15] (.S 13 11 (.F 14 9 (.F 14 15 (.D 15))) (.F 13 15 (.F 14 9 (.F 14 11 (.D 15))))) (.D 13))) (.F 12 9 (.F 12 11 (.Y 13 14 [15] (.S 13 6 (.F 14 9 (.F 14 15 (.D 15))) (.F 13 15 (.F 14 6 (.F 14 9 (.D 15))))) (.D 13)))))) (.S 10 6 (.Y 9 13 [14,15] (.Y 13 14 [15] (.S 14 11 (.S 9 12 (.F 12 15 (.D 13)) (.F 9 15 (.F 13 12 (.D 12)))) (.F 14 12 (.F 14 15 (.F 9 11 (.D 12))))) (.F 13 11 (.F 13 12 (.F 14 9 (.F 12 15 (.D 14)))))) (.F 9 11 (.F 9 12 (.F 13 12 (.F 13 14 (.F 13 15 (.D 14))))))) (.F 10 9 (.Y 12 13 [14,15] (.Y 13 14 [15] (.S 12 6 (.S 13 11 (.F 14 9 (.F 14 15 (.D 15))) (.F 13 15 (.F 14 9 (.F 14 11 (.D 15))))) (.S 12 11 (.S 13 6 (.F 14 9 (.F 14 15 (.D 15))) (.F 13 15 (.F 14 6 (.F 14 9 (.D 15))))) (.F 12 15 (.F 15 6 (.F 13 11 (.F 9 14 (.D 14))))))) (.F 13 6 (.D 13))) (.F 12 6 (.D 12)))))) (.F 10 6 (.F 10 9 (.Y 12 13 [14,15] (.Y 12 14 [15] (.Y 15 13 [14] (.F 14 9 (.F 12 11 (.D 13))) (.F 13 9 (.F 13 11 (.F 12 15 (.D 14))))) (.F 12 9 (.F 12 11 (.F 13 14 (.F 13 15 (.D 14)))))) (.D 12))))))) (.F 8 10 (.F 8 11 (.Y 12 13 [14,15] (.Y 12 14 [15] (.S 13 6 (.S 14 9 (.S 12 10 (.S 13 11 (.F 14 15 (.F 9 6 (.D 15))) (.F 13 15 (.F 14 11 (.F 6 9 (.D 15))))) (.S 12 11 (.S 13 10 (.F 14 15 (.F 9 6 (.D 15))) (.F 13 15 (.F 14 10 (.F 6 9 (.D 15))))) (.F 12 15 (.F 15 10 (.F 13 11 (.F 6 9 (.D 14))))))) (.S 14 10 (.F 14 15 (.S 12 9 (.F 9 11 (.F 6 15 (.D 13))) (.F 12 11 (.F 13 9 (.F 6 15 (.D 9)))))) (.F 14 11 (.F 14 15 (.S 12 9 (.F 9 10 (.F 6 15 (.D 13))) (.F 12 10 (.F 13 9 (.F 6 15 (.D 9))))))))) (.S 13 9 (.S 13 10 (.S 14 6 (.S 12 11 (.F 14 15 (.F 6 9 (.D 15))) (.F 12 15 (.F 14 11 (.F 6 9 (.D 15))))) (.F 14 11 (.F 14 15 (.F 12 6 (.D 6))))) (.S 13 11 (.S 14 6 (.S 12 10 (.F 14 15 (.F 6 9 (.D 15))) (.F 12 15 (.F 14 10 (.F 6 9 (.D 15))))) (.F 14 10 (.F 14 15 (.F 12 6 (.D 6))))) (.F 13 15 (.S 14 6 (.S 12 10 (.F 14 11 (.F 9 6 (.D 15))) (.F 12 11 (.F 14 10 (.F 9 6 (.D 15))))) (.F 14 10 (.D 14)))))) (.S 13 10 (.F 13 15 (.S 14 6 (.S 12 9 (.F 9 11 (.F 6 15 (.D 14))) (.F 12 11 (.F 14 9 (.F 6 15 (.D 9))))) (.F 14 9 (.F 14 11 (.F 12 6 (.D 6)))))) (.F 13 11 (.F 13 15 (.S 14 6 (.S 12 9 (.F 9 10 (.F 6 15 (.D 14))) (.F 12 10 (.F 14 9 (.F 6 15 (.D 9))))) (.F 14 9 (.F 14 10 (.F 12 6 (.D 6)))))))))) (.S 12 6 (.S 12 9 (.Y 13 14 [15] (.S 14 10 (.F 14 15 (.F 13 11 (.F 6 15 (.D 9)))) (.F 14 11 (.F 14 15 (.F 13 10 (.F 6 15 (.D 9)))))) (.F 13 10 (.D 13))) (.S 12 10 (.Y 13 14 [15] (.S 14 9 (.S 13 11 (.F 14 15 (.F 9 6 (.D 15))) (.F 13 15 (.F 14 11 (.F 6 9 (.D 15))))) (.F 14 11 (.F 14 15 (.F 13 9 (.F 6 15 (.D 9)))))) (.F 13 9 (.F 13 11 (.F 14 6 (.F 14 9 (.F 14 15 (.D 15))))))) (.F 12 11 (.Y 13 14 [15] (.S 14 9 (.S 13 10 (.F 14 15 (.F 9 6 (.D 15))) (.F 13 15 (.F 14 10 (.F 6 9 (.D 15))))) (.F 14 10 (.F 14 15 (.F 13 9 (.F 6 15 (.D 9)))))) (.F 13 9 (.F 13 10 (.F 14 6 (.F 14 9 (.F 14 15 (.D 15)))))))))) (.S 12 9 (.S 12 10 (.Y 13 14 [15] (.S 14 6 (.S 13 11 (.F 14 15 (.F 6 9 (.D 15))) (.F 13 15 (.F 14 11 (.F 6 9 (.D 15))))) (.F 14 11 (.F 14 15 (.F 13 6 (.D 6))))) (.F 13 6 (.F 13 11 (.F 14 6 (.F 14 9 (.F 14 15 (.D 15))))))) (.F 12 11 (.Y 13 14 [15] (.S 14 6 (.S 13 10 (.F 14 15 (.F 6 9 (.D 15))) (.F 13 15 (.F 14 10 (.F 6 9 (.D 15))))) (.F 14 10 (.F 14 15 (.F 13 6 (.D 6))))) (.F 13 6 (.F 13 10 (.F 14 6 (.F 14 9 (.F 14 15 (.D 15))))))))) (.F 12 10 (.D 12))))) (.S 12 6 (.S 12 9 (.S 12 10 (.Y 6 13 [14,15] (.Y 13 14 [15] (.S 13 11 (.F 14 9 (.F 14 15 (.D 15))) (.F 13 15 (.F 14 9 (.F 14 11 (.D 15))))) (.D 13)) (.F 6 11 (.F 13 9 (.F 13 14 (.F 13 15 (.D 14)))))) (.F 12 11 (.Y 6 13 [14,15] (.Y 13 14 [15] (.S 13 10 (.F 14 9 (.F 14 15 (.D 15))) (.F 13 15 (.F 14 9 (.F 14 10 (.D 15))))) (.D 13)) (.F 6 10 (.F 13 9 (.F 13 14 (.F 13 15 (.D 14)))))))) (.F 12 10 (.D 12))) (.F 12 9 (.F 12 10 (.D 12))))))))) (.F 7 9 (.Y 8 11 [12,13,14,15] (.Y 8 12 [13,14,15] (.Y 10 13 [14,15] (.Y 10 11 [12] (.Y 11 14 [15] (.S 14 6 (.S 14 9 (.F 15 6 (.F 12 13 (.F 12 15 (.D 13)))) (.F 14 15 (.S 15 9 (.S 6 12 (.F 12 13 (.F 13 15 (.L 17268645176012251905 11226882278508496740))) (.F 6 13 (.F 12 13 (.F 12 15 (.L 17251226717116769025 11226882278508496740))))) (.F 15 12 (.F 15 13 (.F 6 9 (.D 12))))))) (.F 14 9 (.F 14 15 (.S 6 12 (.S 6 13 (.F 12 15 (.D 13)) (.F 6 15 (.F 12 13 (.D 13)))) (.F 6 13 (.F 6 15 (.F 12 13 (.D 12)))))))) (.S 11 6 (.Y 6 14 [15] (.S 15 9 (.S 12 13 (.S 12 14 (.F 13 15 (.D 14)) (.F 12 15 (.F 13 14 (.D 14)))) (.F 12 14 (.F 12 15 (.F 13 14 (.D 13))))) (.F 15 12 (.F 15 13 (.F 15 14 (.F 12 9 (.D 13)))))) (.F 6 9 (.F 14 12 (.F 14 13 (.F 12 15 (.D 13)))))) (.F 11 9 (.Y 6 14 [15] (.S 14 12 (.S 6 13 (.F 12 15 (.F 13 15 (.D 14))) (.F 6 15 (.F 12 13 (.F 13 15 (.D 14))))) (.F 14 13 (.F 14 15 (.F 6 12 (.D 12))))) (.F 6 12 (.F 6 13 (.F 14 12 (.F 13 15 (.D 14))))))))) (.Y 10 14 [15] (.Y 11 13 [14] (.S 11 6 (.S 12 9 (.F 13 15 (.F 6 14 (.F 14 12 (.D 15)))) (.F 12 14 (.F 12 15 (.S 13 9 (.F 14 6 (.D 15)) (.F 13 15 (.F 15 9 (.F 6 14 (.L 15778482568723768065 14321400032620740900)))))))) (.S 11 9 (.S 12 6 (.S 12 14 (.F 14 15 (.F 6 13 (.D 15))) (.F 12 15 (.F 14 6 (.F 13 15 (.D 14))))) (.F 12 14 (.F 12 15 (.F 14 6 (.D 6))))) (.F 11 15 (.S 12 6 (.S 12 9 (.F 13 6 (.D 14)) (.F 12 14 (.S 13 6 (.F 15 9 (.F 14 15 (.L 17268645176012251905 13578059803483210020))) (.F 13 9 (.F 6 15 (.D 14)))))) (.F 12 9 (.F 12 14 (.F 13 6 (.D 6)))))))) (.S 11 6 (.Y 12 13 [14] (.S 11 9 (.F 12 15 (.F 13 6 (.D 14))) (.F 11 15 (.F 12 9 (.F 14 6 (.F 13 15 (.D 14)))))) (.F 12 9 (.F 11 15 (.D 12)))) (.F 11 9 (.F 11 15 (.Y 12 13 [14] (.F 12 6 (.F 13 15 (.F 6 14 (.D 14)))) (.D 12)))))) (.F 10 6 (.Y 13 11 [12] (.Y 11 14 [15] (.S 12 6 (.F 14 9 (.F 12 15 (.F 13 15 (.D 14)))) (.F 12 9 (.F 12 15 (.F 13 15 (.F 6 14 (.D 14)))))) (.F 11 9 (.Y 12 14 [15] (.S 12 6 (.F 14 13 (.F 14 15 (.D 15))) (.F 12 15 (.F 14 6 (.F 13 15 (.D 14))))) (.D 12)))) (.Y 13 14 [15] (.Y 14 11 [12] (.S 12 6 (.S 11 9 (.F 12 15 (.F 13 15 (.D 14))) (.F 11 15 (.F 12 9 (.D 13)))) (.F 12 9 (.F 12 15 (.F 11 6 (.F 13 15 (.D 14)))))) (.F 14 9 (.F 11 6 (.F 11 15 (.D 12))))) (.D 13)))))) (.Y 10 11 [12] (.F 10 6 (.Y 11 13 [14,15] (.Y 13 14 [15] (.S 13 9 (.F 15 6 (.F 12 14 (.F 12 15 (.D 14)))) (.F 13 15 (.Y 12 14 [15] (.F 15 6 (.F 12 9 (.D 14))) (.F 12 6 (.F 12 9 (.D 14)))))) (.D 13)) (.F 11 9 (.Y 12 13 [14,15] (.Y 13 14 [15] (.F 14 6 (.F 12 15 (.D 13))) (.D 13)) (.D 12))))) (.D 10))) (.S 8 6 (.Y 10 12 [13,14,15] (.Y 10 13 [14,15] (.Y 11 12 [13] (.Y 11 14 [15] (.S 12 9 (.F 14 13 (.F 14 15 (.F 13 6 (.D 15)))) (.F 12 15 (.F 14 9 (.F 13 6 (.F 13 14 (.D 15)))))) (.F 11 9 (.Y 12 14 [15] (.F 13 6 (.F 13 15 (.D 14))) (.D 12)))) (.Y 11 14 [15] (.Y 14 12 [13] (.S 11 9 (.F 13 6 (.F 12 15 (.D 13))) (.F 11 15 (.F 14 9 (.F 12 6 (.D 13))))) (.F 14 9 (.F 11 15 (.F 12 6 (.F 12 15 (.D 13)))))) (.D 11))) (.S 10 6 (.Y 11 13 [14,15] (.Y 13 14 [15] (.S 14 9 (.S 11 12 (.F 12 15 (.D 13)) (.F 11 15 (.F 13 12 (.D 12)))) (.F 14 12 (.F 14 15 (.F 11 9 (.D 12))))) (.F 13 9 (.F 13 12 (.F 14 11 (.F 12 15 (.D 14)))))) (.F 11 9 (.F 11 12 (.F 13 12 (.F 13 14 (.F 13 15 (.D 14))))))) (.F 10 11 (.Y 11 13 [14,15] (.Y 13 14 [15] (.S 13 9 (.F 15 6 (.F 12 14 (.F 12 15 (.D 14)))) (.F 13 15 (.Y 12 14 [15] (.F 15 6 (.F 12 9 (.D 14))) (.F 12 6 (.F 12 9 (.D 14)))))) (.D 13)) (.F 11 9 (.Y 12 13 [14,15] (.Y 13 14 [15] (.F 14 6 (.F 12 15 (.D 13))) (.D 13)) (.D 12))))))) (.F 10 6 (.D 10))) (.F 8 10 (.Y 10 12 [13,14,15] (.Y 11 13 [14,15] (.Y 11 14 [15] (.Y 15 13 [14] (.S 14 6 (.S 13 9 (.F 14 12 (.F 6 15 (.D 12))) (.F 13 12 (.F 14 9 (.F 12 6 (.D 15))))) (.F 14 9 (.F 14 12 (.F 13 6 (.F 6 12 (.D 15)))))) (.F 15 6 (.F 15 9 (.F 13 6 (.F 13 12 (.D 12)))))) (.S 11 6 (.Y 13 14 [15] (.S 14 9 (.S 6 12 (.F 13 15 (.F 14 12 (.D 15))) (.F 6 15 (.F 13 12 (.F 12 15 (.D 14))))) (.F 14 12 (.F 14 15 (.F 13 9 (.F 12 6 (.D 15)))))) (.F 13 9 (.F 13 12 (.F 14 6 (.F 14 12 (.F 14 15 (.D 15))))))) (.F 11 9 (.Y 6 14 [15] (.S 14 12 (.S 6 13 (.F 12 15 (.F 13 15 (.D 14))) (.F 6 15 (.F 12 13 (.F 13 15 (.D 14))))) (.F 14 13 (.F 14 15 (.F 6 12 (.D 12))))) (.F 6 12 (.F 6 13 (.F 14 12 (.F 13 15 (.D 14))))))))) (.F 11 6 (.F 11 9 (.Y 12 13 [14,15] (.Y 13 14 [15] (.F 14 6 (.F 12 15 (.D 13))) (.D 13)) (.D 12))))) (.F 10 6 (.Y 11 12 [13,14,15] (.Y 11 13 [14,15] (.Y 12 14 [15] (.S 13 6 (.F 14 9 (.F 12 15 (.D 13))) (.F 13 9 (.F 13 15 (.F 12 6 (.D 14))))) (.F 12 6 (.F 12 9 (.F 13 14 (.F 13 15 (.D 14)))))) (.F 11 9 (.Y 12 13 [14,15] (.Y 13 14 [15] (.F 14 6 (.F 12 15 (.D 13))) (.D 13)) (.D 12)))) (.D 11))))))) (.F 8 6 (.F 8 10 (.Y 10 11 [12,13,14,15] (.Y 11 12 [13,14,15] (.Y 11 13 [14,15] (.Y 12 14 [15] (.S 13 6 (.F 14 9 (.F 12 15 (.D 13))) (.F 13 9 (.F 13 15 (.F 12 6 (.D 14))))) (.F 12 6 (.F 12 9 (.F 13 14 (.F 13 15 (.D 14)))))) (.F 11 9 (.Y 12 13 [14,15] (.Y 13 14 [15] (.F 14 6 (.F 12 15 (.D 13))) (.D 13)) (.D 12)))) (.D 11)) (.D 10))))))) (.F 5 8 (.Y 6 10 [11,12,13,14,15] (.Y 6 11 [12,13,14,15] (.Y 8 12 [13,14,15] (.Y 12 13 [14,15] (.Y 12 10 [11] (.Y 10 14 [15] (.S 14 7 (.S 11 9 (.S 11 13 (.F 13 15 (.F 9 14 (.D 15))) (.F 11 15 (.F 13 9 (.D 13)))) (.F 11 13 (.F 11 15 (.F 13 9 (.F 9 14 (.D 15)))))) (.F 14 9 (.F 14 15 (.S 15 7 (.S 9 11 (.F 11 13 (.F 13 15 (.L 17279633050136954625 15706986374155501860))) (.F 9 13 (.F 11 13 (.F 11 15 (.L 13388628731363542785 17265231776506216740))))) (.F 15 11 (.F 15 13 (.F 9 7 (.D 11)))))))) (.S 10 7 (.Y 9 14 [15] (.S 14 11 (.S 9 13 (.F 11 15 (.F 13 15 (.D 14))) (.F 9 15 (.F 11 13 (.F 13 15 (.D 14))))) (.F 14 13 (.F 14 15 (.F 9 11 (.D 11))))) (.F 9 11 (.F 9 13 (.F 14 11 (.F 13 15 (.D 14)))))) (.F 10 9 (.Y 9 14 [15] (.S 15 7 (.S 11 13 (.S 11 14 (.F 13 15 (.D 14)) (.F 11 15 (.F 13 14 (.D 14)))) (.F 11 14 (.F 11 15 (.F 13 14 (.D 13))))) (.F 15 11 (.F 15 13 (.F 15 14 (.F 11 7 (.D 13)))))) (.F 9 7 (.F 14 11 (.F 14 13 (.F 11 15 (.D 13))))))))) (.Y 12 14 [15] (.Y 10 13 [14] (.S 10 7 (.S 11 9 (.S 11 14 (.F 14 15 (.F 9 13 (.D 15))) (.F 11 15 (.F 14 9 (.F 13 15 (.D 14))))) (.F 11 14 (.F 11 15 (.F 14 9 (.D 9))))) (.S 10 9 (.S 11 7 (.F 13 15 (.F 9 14 (.F 14 11 (.D 15)))) (.F 11 14 (.F 11 15 (.S 13 7 (.F 14 9 (.D 15)) (.F 13 15 (.F 15 7 (.F 9 14 (.L 8921039625121243905 15924281482763338020)))))))) (.F 10 15 (.S 11 7 (.F 13 9 (.F 9 11 (.D 14))) (.F 11 9 (.F 11 14 (.S 13 7 (.F 9 15 (.D 14)) (.F 13 9 (.F 15 7 (.F 14 15 (.L 8921039625121243905 12438502174406770980))))))))))) (.S 10 7 (.Y 11 13 [14] (.F 14 9 (.F 13 15 (.F 11 9 (.F 10 15 (.D 14))))) (.F 11 9 (.F 10 15 (.D 11)))) (.F 10 9 (.F 10 15 (.Y 11 13 [14] (.F 11 7 (.F 14 9 (.F 13 15 (.D 14)))) (.D 11)))))) (.F 12 9 (.Y 13 10 [11] (.Y 10 14 [15] (.S 11 7 (.F 13 15 (.D 14)) (.F 11 9 (.F 11 15 (.F 14 7 (.F 13 15 (.D 14)))))) (.F 10 7 (.Y 11 14 [15] (.S 11 9 (.F 14 13 (.F 14 15 (.D 15))) (.F 11 15 (.F 14 9 (.F 13 15 (.D 14))))) (.D 11)))) (.Y 13 14 [15] (.Y 14 10 [11] (.S 11 7 (.F 13 15 (.F 10 9 (.F 11 15 (.D 14)))) (.F 11 9 (.F 11 15 (.F 10 7 (.F 13 15 (.D 14)))))) (.F 14 7 (.F 10 9 (.F 10 15 (.D 11))))) (.D 13)))))) (.Y 12 10 [11] (.F 12 9 (.Y 10 13 [14,15] (.Y 13 14 [15] (.S 13 7 (.F 15 9 (.F 11 14 (.F 11 15 (.D 14)))) (.F 13 15 (.Y 11 14 [15] (.F 15 7 (.F 11 9 (.D 14))) (.F 11 7 (.F 11 9 (.D 14)))))) (.D 13)) (.F 10 7 (.Y 11 13 [14,15] (.Y 13 14 [15] (.F 14 9 (.F 11 15 (.D 13))) (.D 13)) (.D 11))))) (.D 12))) (.Y 8 10 [11] (.Y 10 12 [13,14,15] (.Y 11 13 [14,15] (.Y 11 14 [15] (.Y 15 13 [14] (.S 14 7 (.F 15 9 (.F 13 12 (.F 9 14 (.D 12)))) (.F 14 9 (.F 14 12 (.F 13 7 (.F 9 15 (.D 12)))))) (.F 15 7 (.F 13 9 (.F 13 12 (.F 9 15 (.D 12)))))) (.S 11 7 (.Y 9 14 [15] (.S 14 12 (.S 9 13 (.F 12 15 (.F 13 15 (.D 14))) (.F 9 15 (.F 12 13 (.F 13 15 (.D 14))))) (.F 14 13 (.F 14 15 (.F 9 12 (.D 12))))) (.F 9 12 (.F 9 13 (.F 14 12 (.F 13 15 (.D 14)))))) (.F 11 9 (.Y 13 14 [15] (.S 14 7 (.S 9 12 (.F 13 15 (.F 14 12 (.D 15))) (.F 9 15 (.F 13 12 (.F 12 15 (.D 14))))) (.F 14 12 (.F 14 15 (.F 13 7 (.F 12 9 (.D 15)))))) (.F 13 7 (.F 13 12 (.F 14 9 (.F 14 12 (.F 14 15 (.D 15)))))))))) (.F 11 7 (.F 11 9 (.Y 12 13 [14,15] (.Y 13 14 [15] (.F 14 9 (.F 12 15 (.D 13))) (.D 13)) (.D 12))))) (.F 10 9 (.Y 11 12 [13,14,15] (.Y 11 13 [14,15] (.Y 12 14 [15] (.S 13 7 (.F 14 9 (.F 12 15 (.D 13))) (.F 13 9 (.F 13 15 (.F 12 7 (.D 14))))) (.F 12 7 (.F 12 9 (.F 13 14 (.F 13 15 (.D 14)))))) (.F 11 7 (.Y 12 13 [14,15] (.Y 13 14 [15] (.F 14 9 (.F 12 15 (.D 13))) (.D 13)) (.D 12)))) (.D 11)))) (.D 8))) (.S 6 8 (.Y 9 11 [12,13,14,15] (.Y 11 12 [13,14,15] (.Y 12 13 [14,15] (.Y 13 14 [15] (.S 11 7 (.S 12 10 (.F 10 15 (.D 13)) (.F 12 15 (.F 13 10 (.F 10 9 (.D 14))))) (.S 11 10 (.S 12 7 (.F 13 15 (.F 14 9 (.F 10 15 (.D 14)))) (.F 12 15 (.F 13 7 (.F 9 14 (.D 10))))) (.F 11 15 (.S 12 7 (.F 13 10 (.F 14 9 (.F 10 15 (.D 14)))) (.F 12 10 (.F 10 7 (.F 9 14 (.D 13)))))))) (.F 13 7 (.F 13 10 (.Y 11 14 [15] (.F 12 15 (.F 9 10 (.D 14))) (.D 11))))) (.F 12 7 (.F 12 10 (.Y 9 13 [14,15] (.Y 11 14 [15] (.F 13 10 (.F 13 15 (.D 14))) (.D 11)) (.D 9))))) (.F 11 7 (.F 11 10 (.Y 9 12 [13,14,15] (.Y 10 13 [14,15] (.F 14 12 (.F 14 13 (.F 12 15 (.D 13)))) (.D 10)) (.D 9))))) (.F 9 7 (.F 9 10 (.Y 10 11 [12,13,14,15] (.Y 11 12 [13,14,15] (.Y 11 13 [14,15] (.F 12 14 (.F 12 15 (.D 13))) (.D 11)) (.D 11)) (.D 10))))) (.F 6 9 (.Y 8 11 [12,13,14,15] (.Y 10 12 [13,14,15] (.Y 12 13 [14,15] (.Y 10 14 [15] (.S 14 7 (.S 12 11 (.F 13 9 (.F 11 15 (.D 13))) (.F 12 15 (.F 13 9 (.F 13 11 (.F 11 14 (.D 15)))))) (.F 14 11 (.F 14 15 (.F 12 7 (.F 15 9 (.F 11 13 (.D 13))))))) (.S 10 7 (.Y 12 14 [15] (.S 13 9 (.F 14 11 (.F 11 15 (.F 13 15 (.D 14)))) (.F 13 11 (.F 13 15 (.F 11 9 (.D 14))))) (.F 12 11 (.Y 13 14 [15] (.F 14 9 (.F 11 15 (.D 13))) (.D 13)))) (.F 10 11 (.Y 11 14 [15] (.S 12 7 (.F 15 9 (.F 13 14 (.F 13 15 (.D 14)))) (.F 12 15 (.S 13 7 (.F 15 9 (.F 13 14 (.D 14))) (.F 13 9 (.F 13 14 (.F 14 7 (.D 15))))))) (.D 11))))) (.F 12 7 (.F 12 11 (.Y 10 13 [14,15] (.F 13 14 (.F 13 15 (.F 14 9 (.F 14 11 (.D 15))))) (.D 10))))) (.F 10 7 (.F 10 11 (.Y 9 12 [13,14,15] (.Y 12 13 [14,15] (.Y 13 14 [15] (.F 14 11 (.F 12 15 (.D 13))) (.D 13)) (.D 12)) (.D 9))))) (.F 8 10 (.Y 10 11 [12,13,14,15] (.Y 11 12 [13,14,15] (.Y 11 13 [14,15] (.Y 12 14 [15] (.S 13 7 (.F 14 9 (.F 12 15 (.D 13))) (.F 13 9 (.F 13 15 (.F 12 7 (.D 14))))) (.F 12 7 (.F 12 9 (.F 13 14 (.F 13 15 (.D 14)))))) (.F 11 7 (.Y 12 13 [14,15] (.Y 13 14 [15] (.F 14 9 (.F 12 15 (.D 13))) (.D 13)) (.D 12)))) (.D 11)) (.D 10))))))) (.F 6 8 (.F 6 9 (.Y 10 11 [12,13,14,15] (.Y 10 12 [13,14,15] (.Y 11 13 [14,15] (.Y 12 14 [15] (.S 10 7 (.S 11 9 (.F 12 15 (.F 13 14 (.D 13))) (.F 11 15 (.F 12 9 (.D 13)))) (.S 10 9 (.S 11 7 (.F 12 15 (.F 13 14 (.D 13))) (.F 11 15 (.F 12 7 (.D 13)))) (.F 10 15 (.F 15 7 (.F 11 9 (.D 12)))))) (.F 12 7 (.F 12 9 (.F 13 14 (.F 10 15 (.D 11)))))) (.F 11 7 (.F 11 9 (.Y 10 13 [14,15] (.F 12 14 (.F 12 15 (.D 13))) (.D 10))))) (.F 10 7 (.F 10 9 (.Y 11 12 [13,14,15] (.Y 11 13 [14,15] (.F 12 14 (.F 12 15 (.D 13))) (.D 11)) (.D 11))))) (.D 10)))))))
theorem ok_c16_ch : G5.checkTree false false 16 (G5.edgesA (G5.c5Base ++ [(5,7)])) (G5.edgesD (G5.c5Base ++ [(5,7)])) 0 tree_c16_ch = true := by decide +kernel

lemma allKernelCerts : G5.KernelCerts :=
  ⟨⟨tree_c10, ok_c10⟩, ⟨tree_g6_14, ok_g6_14⟩, ⟨tree_g6_16, ok_g6_16⟩,
   ⟨tree_c12_nc, ok_c12_nc⟩, ⟨tree_c12_ch, ok_c12_ch⟩,
   ⟨tree_c14_nc, ok_c14_nc⟩, ⟨tree_c14_ch, ok_c14_ch⟩,
   ⟨tree_c16_nc, ok_c16_nc⟩, ⟨tree_c16_ch, ok_c16_ch⟩⟩

def adjM {V E : Type} (M : MGraph V E) (u v : V) : Prop :=
  ∃ e : E, M.ends e = s(u, v)

instance instDecidableRelAdjM {V E : Type} [Fintype E] [DecidableEq V] (M : MGraph V E) :
    DecidableRel (adjM M) := fun _ _ => Fintype.decidableExistsFintype

lemma cubicGirth5V_of_mgraph {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (hcub : IsCubic M)
    (hsimp : ∀ e1 e2 : E, M.ends e1 = M.ends e2 → e1 = e2)
    (htf : ∀ x y z : V, ∀ e1 e2 e3 : E,
      M.ends e1 = s(x, y) → M.ends e2 = s(y, z) → M.ends e3 = s(z, x) → False)
    (h4f : ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      adjM M a b → adjM M b c → adjM M c d → adjM M d a → False) :
    G5.CubicGirth5V V (adjM M) := by
  refine ⟨?_, ?_, ?_, ?_, h4f⟩
  · rintro a b ⟨e, he⟩; exact ⟨e, by rw [he, Sym2.eq_swap]⟩
  · rintro a ⟨e, he⟩; exact M.loopless e (by rw [he]; exact Sym2.mk_isDiag_iff.mpr rfl)
  · intro a
    rw [← hcub a]; unfold mdeg
    symm
    apply Finset.card_bij (fun e he => (ends_eq_of_mem M (mem_filter.mp he).2).choose)
    · intro e he
      have hspec := (ends_eq_of_mem M (mem_filter.mp he).2).choose_spec
      exact mem_filter.mpr ⟨mem_univ _, ⟨e, hspec.2⟩⟩
    · intro e1 he1 e2 he2 hEq
      have h1 := (ends_eq_of_mem M (mem_filter.mp he1).2).choose_spec.2
      have h2 := (ends_eq_of_mem M (mem_filter.mp he2).2).choose_spec.2
      exact hsimp e1 e2 (h1.trans (hEq ▸ h2.symm))
    · intro b hb
      obtain ⟨e, he⟩ := (mem_filter.mp hb).2
      have ha : a ∈ M.ends e := by rw [he]; simp
      refine ⟨e, mem_filter.mpr ⟨mem_univ _, ha⟩, ?_⟩
      have hspec := (ends_eq_of_mem M ha).choose_spec
      have hpair : s(a, (ends_eq_of_mem M ha).choose) = s(a, b) := hspec.2.symm.trans he
      rw [Sym2.eq_iff] at hpair
      rcases hpair with ⟨_, h⟩ | ⟨_, h2⟩
      · exact h
      · exact absurd h2 hspec.1
  · rintro a b c ⟨e1, h1⟩ ⟨e2, h2⟩ ⟨e3, h3⟩
    exact htf a b c e1 e2 e3 h1 h2 h3

lemma has3EC_of_sym2_col {V E : Type} [Fintype E] [DecidableEq V]
    (M : MGraph V E) (col : Sym2 V → Fin 3)
    (hcol : ∀ u : V, ∀ c : Fin 3, ∃ v : V, adjM M u v ∧ col s(u, v) = c) :
    Has3EC M := by
  refine ⟨fun e => col (M.ends e), fun u => ?_⟩
  ext c
  simp only [mem_image, incEdges, mem_filter, mem_univ, true_and, iff_true]
  obtain ⟨v, ⟨e, he⟩, hcv⟩ := hcol u c
  exact ⟨e, by rw [he]; simp, by rw [he]; exact hcv⟩

def bfsToPFun : Fin 10 → Fin 10 := ![0, 1, 4, 5, 2, 6, 3, 9, 7, 8]
def pToBfsFun : Fin 10 → Fin 10 := ![0, 1, 4, 6, 2, 3, 5, 8, 9, 7]

def bfsToP : Fin 10 ≃ Fin 10 where
  toFun := bfsToPFun
  invFun := pToBfsFun
  left_inv := by decide
  right_inv := by decide

lemma petersenBfsAdj_iff_pEdge :
    ∀ u v : Fin 10, G5.bit (G5.listGet G5.petersenBfsAdj u.1) v.1 = true ↔
      ∃ e : Fin 15, s((pEdgeEnds e).1, (pEdgeEnds e).2) = s(bfsToP u, bfsToP v) := by
  decide +kernel

lemma pEdgeEnds_sym2_inj :
    ∀ e1 e2 : Fin 15,
      s((pEdgeEnds e1).1, (pEdgeEnds e1).2) = s((pEdgeEnds e2).1, (pEdgeEnds e2).2) → e1 = e2 := by
  decide

lemma isPetersenIso_of_bfsAdj {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (hsimp : ∀ e1 e2 : E, M.ends e1 = M.ends e2 → e1 = e2)
    (ψ : V ≃ Fin 10)
    (hψ : ∀ u v : V, adjM M u v ↔ G5.bit (G5.listGet G5.petersenBfsAdj (ψ u).1) (ψ v).1 = true) :
    IsPetersenIso M := by
  let ψ' : V ≃ Fin 10 := ψ.trans bfsToP
  have hex : ∀ e : E, ∃ x : Fin 15,
      Sym2.map ψ' (M.ends e) = s((pEdgeEnds x).1, (pEdgeEnds x).2) := by
    intro e
    obtain ⟨u, v, _, he⟩ := ends_eq_pair M e
    have hadj : G5.bit (G5.listGet G5.petersenBfsAdj (ψ u).1) (ψ v).1 = true :=
      (hψ u v).mp ⟨e, he⟩
    obtain ⟨x, hx⟩ := (petersenBfsAdj_iff_pEdge (ψ u) (ψ v)).mp hadj
    exact ⟨x, by rw [he, Sym2.map_mk]; exact hx.symm⟩
  let f : E → Fin 15 := fun e => (hex e).choose
  have hf_spec : ∀ e : E, Sym2.map ψ' (M.ends e) = s((pEdgeEnds (f e)).1, (pEdgeEnds (f e)).2) :=
    fun e => (hex e).choose_spec
  have hfinj : Function.Injective f := by
    intro e1 e2 heq
    apply hsimp
    apply Sym2.map.injective ψ'.injective
    rw [hf_spec e1, hf_spec e2, heq]
  have hfsurj : Function.Surjective f := by
    intro x
    let u0 : Fin 10 := bfsToP.symm (pEdgeEnds x).1
    let v0 : Fin 10 := bfsToP.symm (pEdgeEnds x).2
    have hbit : G5.bit (G5.listGet G5.petersenBfsAdj u0.1) v0.1 = true :=
      (petersenBfsAdj_iff_pEdge u0 v0).mpr ⟨x, by simp [u0, v0]⟩
    obtain ⟨e, he⟩ := (hψ (ψ.symm u0) (ψ.symm v0)).mpr (by simpa using hbit)
    refine ⟨e, ?_⟩
    apply pEdgeEnds_sym2_inj
    rw [← hf_spec e, he, Sym2.map_mk]
    simp [ψ', u0, v0]
  exact ⟨ψ', Equiv.ofBijective f ⟨hfinj, hfsurj⟩, hf_spec⟩

/- ### Part 4a: Cubic Induction (`n ≤ 8`, `n = 10`, `n ≤ 14`) -/

lemma card_fourCycle_verts {V E : Type} [Fintype V] [DecidableEq V]
    {M : MGraph V E} (fc : FourCycleData M) :
    fc.verts.card = 4 := by
  unfold FourCycleData.verts
  rw [card_insert_of_notMem (by simp [fc.hab, fc.hac, fc.had]),
      card_insert_of_notMem (by simp [fc.hbc, fc.hbd]),
      card_pair fc.hcd]

lemma card_compl_fourCycle_verts {V E : Type} [Fintype V] [DecidableEq V]
    {M : MGraph V E} (fc : FourCycleData M) :
    Fintype.card {v : V // v ∉ fc.verts} = Fintype.card V - 4 := by
  have h1 : Fintype.card {v : V // v ∉ fc.verts} = fc.vertsᶜ.card := by
    rw [← Fintype.card_coe]; apply Fintype.card_congr
    exact ⟨fun x => ⟨x.1, mem_compl.mpr x.2⟩, fun x => ⟨x.1, mem_compl.mp x.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [h1, card_compl, card_fourCycle_verts fc]

/-- Theorem 1: Every bridgeless cubic multigraph on at most 8 vertices is 3-edge-colorable. -/
theorem cubic_le_eight_has3EC :
    ∀ (n : ℕ), n ≤ 8 →
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (M : MGraph V E), Fintype.card V = n → IsCubic M → NoOneCut M → Has3EC M := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn8 V E _ _ _ _ M hcard hcub hno1
    have hev : Even n := hcard ▸ even_card_of_isCubic M hcub
    by_cases hn0 : n = 0
    · exact has3EC_of_card_zero M (hcard.trans hn0)
    by_cases hn2 : n = 2
    · exact has3EC_of_card_two M hcub (hcard.trans hn2)
    have hn4 : 4 ≤ n := by rw [Nat.even_iff] at hev; omega
    -- 0-edge-cut reduction
    by_cases h0cut : ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ cutEdges M S = ∅
    · obtain ⟨S, hSne, hScne, h0⟩ := h0cut
      have hSc : S.card < n := by
        have := card_compl S; have := Finset.card_pos.mpr hScne; omega
      have hScc : Sᶜ.card < n := by
        have := card_compl S; have := Finset.card_pos.mpr hSne; omega
      have h0c : cutEdges M Sᶜ = ∅ := by rw [cutEdges_compl]; exact h0
      have hp1 := restrictZeroCut_props M S h0 hcub hno1
      have hp2 := restrictZeroCut_props M Sᶜ h0c hcub hno1
      exact glue_zero_cut_3EC M S h0
        (ih S.card hSc (by omega) _ _ _ (Fintype.card_coe S) hp1.1 hp1.2)
        (ih Sᶜ.card hScc (by omega) _ _ _ (Fintype.card_coe Sᶜ) hp2.1 hp2.2)
    have hno0 : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → cutEdges M S ≠ ∅ :=
      fun S h1 h2 h3 => h0cut ⟨S, h1, h2, h3⟩
    -- 2-edge-cut reduction
    by_cases h2cut : ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ (cutEdges M S).card = 2
    · obtain ⟨S, hSne, hScne, h2⟩ := h2cut
      have hSc : S.card < n := by
        have := card_compl S; have := Finset.card_pos.mpr hScne; omega
      have hScc : Sᶜ.card < n := by
        have := card_compl S; have := Finset.card_pos.mpr hSne; omega
      obtain ⟨e1, e2, he12, hcut_eq⟩ := Finset.card_eq_two.mp h2
      obtain ⟨u1, hu1, v1, hv1, he1⟩ := (mem_cutEdges_iff M S e1).mp (by rw [hcut_eq]; simp)
      obtain ⟨u2, hu2, v2, hv2, he2⟩ := (mem_cutEdges_iff M S e2).mp (by rw [hcut_eq]; simp)
      obtain ⟨hu12, hv12⟩ := two_cut_distinct_ends M hcub hno1 S he12 hcut_eq hu1 hu2 hv1 hv2 he1 he2
      have hp1 := sideTwoCut_props M hcub hno1 S he12 hcut_eq hu1 hu2 hv1 hv2 he1 he2 hu12
      have hp2 := sideTwoCut_props M hcub hno1 Sᶜ he12 (by rw [cutEdges_compl]; exact hcut_eq)
        (mem_compl.mpr hv1) (mem_compl.mpr hv2) (by simpa using hu1) (by simpa using hu2)
        (by rw [he1, Sym2.eq_swap]) (by rw [he2, Sym2.eq_swap]) hv12
      exact glue_two_cut_3EC M S hcut_eq hu1 hu2 hv1 hv2 he1 he2 hu12 hv12
        (ih S.card hSc (by omega) _ _ _ (Fintype.card_coe S) hp1.1 hp1.2)
        (ih Sᶜ.card hScc (by omega) _ _ _ (Fintype.card_coe Sᶜ) hp2.1 hp2.2)
    have hno2 : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → (cutEdges M S).card ≠ 2 :=
      fun S h1 h2 h3 => h2cut ⟨S, h1, h2, h3⟩
    have hsimp := simple_of_no_small_cuts M hcub hno1 hno0 hno2 (by omega)
    by_cases hn4eq : n = 4
    · exact has3EC_of_card_four_simple M hcub hsimp (hcard.trans hn4eq)
    have hn6 : 6 ≤ n := by rw [Nat.even_iff] at hev; omega
    -- Nontrivial 3-edge-cut reduction
    by_cases h3cut : ∃ S : Finset V, 2 ≤ S.card ∧ 2 ≤ Sᶜ.card ∧ (cutEdges M S).card = 3
    · obtain ⟨S, hS2, hSc2, h3⟩ := h3cut
      have hSc : S.card + 1 < n := by have := card_compl S; omega
      have hScc : Sᶜ.card + 1 < n := by have := card_compl S; omega
      have hp1 := contractSide_props M hcub hno1 S h3
      have hp2 := contractSide_props M hcub hno1 Sᶜ (by rw [cutEdges_compl]; exact h3)
      have hc1 : Fintype.card (Option {v : V // v ∈ S}) = S.card + 1 := by
        rw [Fintype.card_option, Fintype.card_coe]
      have hc2 : Fintype.card (Option {v : V // v ∈ Sᶜ}) = Sᶜ.card + 1 := by
        rw [Fintype.card_option, Fintype.card_coe]
      exact glue_three_cut_3EC M S h3
        (ih (S.card + 1) hSc (by omega) _ _ _ hc1 hp1.1 hp1.2)
        (ih (Sᶜ.card + 1) hScc (by omega) _ _ _ hc2 hp2.1 hp2.2)
    have hno3 : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → (cutEdges M S).card ≠ 3 :=
      fun S h1 h2 h3 => h3cut ⟨S, h1, h2, h3⟩
    have htf := triangle_free_of_no_small_cuts M hcub hno1 hno0 hno2 hno3 (by omega)
    -- 4-cycle reduction
    by_cases h4cyc : ∃ a b c d : V,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        adjM M a b ∧ adjM M b c ∧ adjM M c d ∧ adjM M d a
    · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ⟨eab, heab⟩, ⟨ebc, hebc⟩, ⟨ecd, hecd⟩, ⟨eda, heda⟩⟩ := h4cyc
      obtain ⟨fc⟩ := mkFourCycleData M hcub hsimp htf hab hac had hbc hbd hcd heab hebc hecd heda
      have hcub' := smoothFourCycle_isCubic M hcub hsimp fc
      have hno1' := smoothFourCycle_noOneCut M hcub hno1 hsimp hno2 hno3 fc
      have hc' : Fintype.card {v : V // v ∉ fc.verts} = n - 4 := by
        rw [card_compl_fourCycle_verts fc, hcard]
      exact lift_four_cycle_3EC M hcub hsimp fc
        (ih (n - 4) (by omega) (by omega) _ _ _ hc' hcub' hno1')
    · push Not at h4cyc
      have hG := cubicGirth5V_of_mgraph M hcub hsimp htf h4cyc
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      have hge10 := G5.card_ge_ten_of_girth5 hG
      omega

/-- Theorem 2: Every bridgeless cubic multigraph on 10 vertices is either 3-edge-colorable or isomorphic to P_10. -/
theorem cubic_ten_has3EC_or_petersen
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (hcard : Fintype.card V = 10) (hcub : IsCubic M) (hno1 : NoOneCut M) :
    Has3EC M ∨ IsPetersenIso M := by
  by_cases h0cut : ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ cutEdges M S = ∅
  · obtain ⟨S, hSne, hScne, h0⟩ := h0cut
    have h0c : cutEdges M Sᶜ = ∅ := by rw [cutEdges_compl]; exact h0
    have hp1 := restrictZeroCut_props M S h0 hcub hno1
    have hp2 := restrictZeroCut_props M Sᶜ h0c hcub hno1
    have hev1 : Even S.card := (Fintype.card_coe S) ▸ even_card_of_isCubic _ hp1.1
    have hev2 : Even Sᶜ.card := (Fintype.card_coe Sᶜ) ▸ even_card_of_isCubic _ hp2.1
    have hSlt : S.card < 10 := by have := card_compl S; have := Finset.card_pos.mpr hScne; omega
    have hSclt : Sᶜ.card < 10 := by have := card_compl S; have := Finset.card_pos.mpr hSne; omega
    rw [Nat.even_iff] at hev1 hev2
    exact Or.inl (glue_zero_cut_3EC M S h0
      (cubic_le_eight_has3EC S.card (by omega) _ _ _ (Fintype.card_coe S) hp1.1 hp1.2)
      (cubic_le_eight_has3EC Sᶜ.card (by omega) _ _ _ (Fintype.card_coe Sᶜ) hp2.1 hp2.2))
  have hno0 : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → cutEdges M S ≠ ∅ :=
    fun S h1 h2 h3 => h0cut ⟨S, h1, h2, h3⟩
  by_cases h2cut : ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ (cutEdges M S).card = 2
  · obtain ⟨S, hSne, hScne, h2⟩ := h2cut
    obtain ⟨e1, e2, he12, hcut_eq⟩ := Finset.card_eq_two.mp h2
    obtain ⟨u1, hu1, v1, hv1, he1⟩ := (mem_cutEdges_iff M S e1).mp (by rw [hcut_eq]; simp)
    obtain ⟨u2, hu2, v2, hv2, he2⟩ := (mem_cutEdges_iff M S e2).mp (by rw [hcut_eq]; simp)
    obtain ⟨hu12, hv12⟩ := two_cut_distinct_ends M hcub hno1 S he12 hcut_eq hu1 hu2 hv1 hv2 he1 he2
    have hp1 := sideTwoCut_props M hcub hno1 S he12 hcut_eq hu1 hu2 hv1 hv2 he1 he2 hu12
    have hp2 := sideTwoCut_props M hcub hno1 Sᶜ he12 (by rw [cutEdges_compl]; exact hcut_eq)
      (mem_compl.mpr hv1) (mem_compl.mpr hv2) (by simpa using hu1) (by simpa using hu2)
      (by rw [he1, Sym2.eq_swap]) (by rw [he2, Sym2.eq_swap]) hv12
    have hev1 : Even S.card := (Fintype.card_coe S) ▸ even_card_of_isCubic _ hp1.1
    have hev2 : Even Sᶜ.card := (Fintype.card_coe Sᶜ) ▸ even_card_of_isCubic _ hp2.1
    have hSlt : S.card < 10 := by have := card_compl S; have := Finset.card_pos.mpr hScne; omega
    have hSclt : Sᶜ.card < 10 := by have := card_compl S; have := Finset.card_pos.mpr hSne; omega
    rw [Nat.even_iff] at hev1 hev2
    exact Or.inl (glue_two_cut_3EC M S hcut_eq hu1 hu2 hv1 hv2 he1 he2 hu12 hv12
      (cubic_le_eight_has3EC S.card (by omega) _ _ _ (Fintype.card_coe S) hp1.1 hp1.2)
      (cubic_le_eight_has3EC Sᶜ.card (by omega) _ _ _ (Fintype.card_coe Sᶜ) hp2.1 hp2.2))
  have hno2 : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → (cutEdges M S).card ≠ 2 :=
    fun S h1 h2 h3 => h2cut ⟨S, h1, h2, h3⟩
  have hsimp := simple_of_no_small_cuts M hcub hno1 hno0 hno2 (by omega)
  by_cases h3cut : ∃ S : Finset V, 2 ≤ S.card ∧ 2 ≤ Sᶜ.card ∧ (cutEdges M S).card = 3
  · obtain ⟨S, hS2, hSc2, h3⟩ := h3cut
    have hp1 := contractSide_props M hcub hno1 S h3
    have hp2 := contractSide_props M hcub hno1 Sᶜ (by rw [cutEdges_compl]; exact h3)
    have hc1 : Fintype.card (Option {v : V // v ∈ S}) = S.card + 1 := by
      rw [Fintype.card_option, Fintype.card_coe]
    have hc2 : Fintype.card (Option {v : V // v ∈ Sᶜ}) = Sᶜ.card + 1 := by
      rw [Fintype.card_option, Fintype.card_coe]
    have hev1 : Even (S.card + 1) := hc1 ▸ even_card_of_isCubic _ hp1.1
    have hev2 : Even (Sᶜ.card + 1) := hc2 ▸ even_card_of_isCubic _ hp2.1
    have hcomp := card_compl S
    rw [Nat.even_iff] at hev1 hev2
    exact Or.inl (glue_three_cut_3EC M S h3
      (cubic_le_eight_has3EC (S.card + 1) (by omega) _ _ _ hc1 hp1.1 hp1.2)
      (cubic_le_eight_has3EC (Sᶜ.card + 1) (by omega) _ _ _ hc2 hp2.1 hp2.2))
  have hno3 : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → (cutEdges M S).card ≠ 3 :=
    fun S h1 h2 h3 => h3cut ⟨S, h1, h2, h3⟩
  have htf := triangle_free_of_no_small_cuts M hcub hno1 hno0 hno2 hno3 (by omega)
  by_cases h4cyc : ∃ a b c d : V,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      adjM M a b ∧ adjM M b c ∧ adjM M c d ∧ adjM M d a
  · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ⟨eab, heab⟩, ⟨ebc, hebc⟩, ⟨ecd, hecd⟩, ⟨eda, heda⟩⟩ := h4cyc
    obtain ⟨fc⟩ := mkFourCycleData M hcub hsimp htf hab hac had hbc hbd hcd heab hebc hecd heda
    have hcub' := smoothFourCycle_isCubic M hcub hsimp fc
    have hno1' := smoothFourCycle_noOneCut M hcub hno1 hsimp hno2 hno3 fc
    have hc' : Fintype.card {v : V // v ∉ fc.verts} = 6 := by
      rw [card_compl_fourCycle_verts fc, hcard]
    exact Or.inl (lift_four_cycle_3EC M hcub hsimp fc
      (cubic_le_eight_has3EC 6 (by omega) _ _ _ hc' hcub' hno1'))
  · push Not at h4cyc
    have hG := cubicGirth5V_of_mgraph M hcub hsimp htf h4cyc
    obtain ⟨ψ, hψ⟩ := G5.girth5_ten hG hcard allKernelCerts
    exact Or.inr (isPetersenIso_of_bfsAdj M hsimp ψ hψ)



/-- Theorem 3: Every bridgeless cubic multigraph on at most 14 vertices has a Petersen coloring. -/
theorem cubic_le_fourteen_hasPetCol :
    ∀ (n : ℕ), n ≤ 14 →
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (M : MGraph V E), Fintype.card V = n → IsCubic M → NoOneCut M → HasPetCol M := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn14 V E _ _ _ _ M hcard hcub hno1
    by_cases hn8 : n ≤ 8
    · exact hasPetCol_of_has3EC M (cubic_le_eight_has3EC n hn8 V E M hcard hcub hno1)
    by_cases hn10 : n = 10
    · rcases cubic_ten_has3EC_or_petersen M (hcard.trans hn10) hcub hno1 with h3 | hp
      · exact hasPetCol_of_has3EC M h3
      · exact hasPetCol_of_isPetersenIso M hp
    have hev : Even n := hcard ▸ even_card_of_isCubic M hcub
    have hn1214 : n = 12 ∨ n = 14 := by rw [Nat.even_iff] at hev; omega
    by_cases h0cut : ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ cutEdges M S = ∅
    · obtain ⟨S, hSne, hScne, h0⟩ := h0cut
      have hSc : S.card < n := by
        have := card_compl S; have := Finset.card_pos.mpr hScne; omega
      have hScc : Sᶜ.card < n := by
        have := card_compl S; have := Finset.card_pos.mpr hSne; omega
      have h0c : cutEdges M Sᶜ = ∅ := by rw [cutEdges_compl]; exact h0
      have hp1 := restrictZeroCut_props M S h0 hcub hno1
      have hp2 := restrictZeroCut_props M Sᶜ h0c hcub hno1
      exact glue_zero_cut_PetCol M S h0
        (ih S.card hSc (by omega) _ _ _ (Fintype.card_coe S) hp1.1 hp1.2)
        (ih Sᶜ.card hScc (by omega) _ _ _ (Fintype.card_coe Sᶜ) hp2.1 hp2.2)
    have hno0 : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → cutEdges M S ≠ ∅ :=
      fun S h1 h2 h3 => h0cut ⟨S, h1, h2, h3⟩
    by_cases h2cut : ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ (cutEdges M S).card = 2
    · obtain ⟨S, hSne, hScne, h2⟩ := h2cut
      have hSc : S.card < n := by
        have := card_compl S; have := Finset.card_pos.mpr hScne; omega
      have hScc : Sᶜ.card < n := by
        have := card_compl S; have := Finset.card_pos.mpr hSne; omega
      obtain ⟨e1, e2, he12, hcut_eq⟩ := Finset.card_eq_two.mp h2
      obtain ⟨u1, hu1, v1, hv1, he1⟩ := (mem_cutEdges_iff M S e1).mp (by rw [hcut_eq]; simp)
      obtain ⟨u2, hu2, v2, hv2, he2⟩ := (mem_cutEdges_iff M S e2).mp (by rw [hcut_eq]; simp)
      obtain ⟨hu12, hv12⟩ := two_cut_distinct_ends M hcub hno1 S he12 hcut_eq hu1 hu2 hv1 hv2 he1 he2
      have hp1 := sideTwoCut_props M hcub hno1 S he12 hcut_eq hu1 hu2 hv1 hv2 he1 he2 hu12
      have hp2 := sideTwoCut_props M hcub hno1 Sᶜ he12 (by rw [cutEdges_compl]; exact hcut_eq)
        (mem_compl.mpr hv1) (mem_compl.mpr hv2) (by simpa using hu1) (by simpa using hu2)
        (by rw [he1, Sym2.eq_swap]) (by rw [he2, Sym2.eq_swap]) hv12
      exact glue_two_cut_PetCol M S hcut_eq hu1 hu2 hv1 hv2 he1 he2 hu12 hv12
        (ih S.card hSc (by omega) _ _ _ (Fintype.card_coe S) hp1.1 hp1.2)
        (ih Sᶜ.card hScc (by omega) _ _ _ (Fintype.card_coe Sᶜ) hp2.1 hp2.2)
    have hno2 : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → (cutEdges M S).card ≠ 2 :=
      fun S h1 h2 h3 => h2cut ⟨S, h1, h2, h3⟩
    have hsimp := simple_of_no_small_cuts M hcub hno1 hno0 hno2 (by omega)
    by_cases h3cut : ∃ S : Finset V, 2 ≤ S.card ∧ 2 ≤ Sᶜ.card ∧ (cutEdges M S).card = 3
    · obtain ⟨S, hS2, hSc2, h3⟩ := h3cut
      have hSc : S.card + 1 < n := by have := card_compl S; omega
      have hScc : Sᶜ.card + 1 < n := by have := card_compl S; omega
      have hp1 := contractSide_props M hcub hno1 S h3
      have hp2 := contractSide_props M hcub hno1 Sᶜ (by rw [cutEdges_compl]; exact h3)
      have hc1 : Fintype.card (Option {v : V // v ∈ S}) = S.card + 1 := by
        rw [Fintype.card_option, Fintype.card_coe]
      have hc2 : Fintype.card (Option {v : V // v ∈ Sᶜ}) = Sᶜ.card + 1 := by
        rw [Fintype.card_option, Fintype.card_coe]
      exact glue_three_cut_PetCol M S h3
        (ih (S.card + 1) hSc (by omega) _ _ _ hc1 hp1.1 hp1.2)
        (ih (Sᶜ.card + 1) hScc (by omega) _ _ _ hc2 hp2.1 hp2.2)
    have hno3 : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → (cutEdges M S).card ≠ 3 :=
      fun S h1 h2 h3 => h3cut ⟨S, h1, h2, h3⟩
    have htf := triangle_free_of_no_small_cuts M hcub hno1 hno0 hno2 hno3 (by omega)
    by_cases h4cyc : ∃ a b c d : V,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        adjM M a b ∧ adjM M b c ∧ adjM M c d ∧ adjM M d a
    · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ⟨eab, heab⟩, ⟨ebc, hebc⟩, ⟨ecd, hecd⟩, ⟨eda, heda⟩⟩ := h4cyc
      obtain ⟨fc⟩ := mkFourCycleData M hcub hsimp htf hab hac had hbc hbd hcd heab hebc hecd heda
      have hcub' := smoothFourCycle_isCubic M hcub hsimp fc
      have hno1' := smoothFourCycle_noOneCut M hcub hno1 hsimp hno2 hno3 fc
      have hc' : Fintype.card {v : V // v ∉ fc.verts} = n - 4 := by
        rw [card_compl_fourCycle_verts fc, hcard]
      rcases hn1214 with rfl | rfl
      · exact hasPetCol_of_has3EC M (lift_four_cycle_3EC M hcub hsimp fc
          (cubic_le_eight_has3EC 8 (by omega) _ _ _ hc' hcub' hno1'))
      · rcases cubic_ten_has3EC_or_petersen (smoothFourCycle M fc) hc' hcub' hno1' with h3 | hp
        · exact hasPetCol_of_has3EC M (lift_four_cycle_3EC M hcub hsimp fc h3)
        · exact lift_four_cycle_of_petersenIso M hcub hsimp fc hp
    · push Not at h4cyc
      have hG := cubicGirth5V_of_mgraph M hcub hsimp htf h4cyc
      have h1214 : Fintype.card V = 12 ∨ Fintype.card V = 14 ∨ Fintype.card V = 16 := by
        rcases hn1214 with rfl | rfl
        · exact Or.inl hcard
        · exact Or.inr (Or.inl hcard)
      obtain ⟨col, hcol⟩ := G5.girth5_even_ge12 hG h1214 allKernelCerts
      exact hasPetCol_of_has3EC M (has3EC_of_sym2_col M col hcol)

/- ### Part 4b: 4-Cycle Lifting on 16 Vertices -/

/-- Lift any Petersen coloring of `smoothFourCycle M fc` whose two new edges do not form a bad pair. -/
lemma lift_four_cycle_good_PetCol {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (hcub : IsCubic M)
    (hsimp : ∀ e1 e2 : E, M.ends e1 = M.ends e2 → e1 = e2)
    (fc : FourCycleData M)
    (c1 : (Fin 2 ⊕ {e : E // ∀ w ∈ M.ends e, w ∉ fc.verts}) → Fin 15)
    (hc1 : ∀ u : {v : V // v ∉ fc.verts}, ∃ w : Fin 10, (incEdges (smoothFourCycle M fc) u).image c1 = pStar w)
    (hgood : pBadPair (c1 (Sum.inl 0)) (c1 (Sum.inl 1)) = false) :
    HasPetCol M := by
  let x : Fin 15 := c1 (Sum.inl 0)
  let y : Fin 15 := c1 (Sum.inl 1)
  have hinc := fc_incEdges_abcd M hcub hsimp fc
  have hd := fc_edges_distinct M fc
  obtain ⟨k1, k2, k3, k4, wa, wb, wc, wd, ha_u, hb_u, hc_u, hd_u⟩ :=
    pGood_four_cycle_ext x y hgood
  let c : E → Fin 15 := fun e =>
    if e = fc.ea ∨ e = fc.ed then x
    else if e = fc.eb ∨ e = fc.ec then y
    else if e = fc.eab then k1
    else if e = fc.ebc then k2
    else if e = fc.ecd then k3
    else if e = fc.eda then k4
    else if h : ∀ w ∈ M.ends e, w ∉ fc.verts then c1 (Sum.inr ⟨e, h⟩)
    else 0
  have hca : c fc.ea = x := by simp [c]
  have hcd : c fc.ed = x := by simp [c]
  have hcb : c fc.eb = y := by simp [c, hd.1.symm, hd.2.2.2.2.1]
  have hcc : c fc.ec = y := by simp [c, hd.2.1.symm, hd.2.2.2.2.2.1]
  have hcab : c fc.eab = k1 := by
    simp [c, hd.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm]
  have hcbc : c fc.ebc = k2 := by
    simp [c, hd.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm]
  have hccd : c fc.ecd = k3 := by
    simp [c, hd.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm]
  have hcda : c fc.eda = k4 := by
    simp [c, hd.2.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm]
  have hcout : ∀ (e : E) (he : ∀ w ∈ M.ends e, w ∉ fc.verts), c e = c1 (Sum.inr ⟨e, he⟩) := by
    intro e he
    have h1 : e ≠ fc.ea := fun h => he fc.a (by rw [h, fc.hea]; simp) (by simp [FourCycleData.verts])
    have h2 : e ≠ fc.ed := fun h => he fc.d (by rw [h, fc.hed]; simp) (by simp [FourCycleData.verts])
    have h3 : e ≠ fc.eb := fun h => he fc.b (by rw [h, fc.heb]; simp) (by simp [FourCycleData.verts])
    have h4 : e ≠ fc.ec := fun h => he fc.c (by rw [h, fc.hec]; simp) (by simp [FourCycleData.verts])
    have h5 : e ≠ fc.eab := fun h => he fc.a (by rw [h, fc.heab]; simp) (by simp [FourCycleData.verts])
    have h6 : e ≠ fc.ebc := fun h => he fc.b (by rw [h, fc.hebc]; simp) (by simp [FourCycleData.verts])
    have h7 : e ≠ fc.ecd := fun h => he fc.c (by rw [h, fc.hecd]; simp) (by simp [FourCycleData.verts])
    have h8 : e ≠ fc.eda := fun h => he fc.d (by rw [h, fc.heda]; simp) (by simp [FourCycleData.verts])
    dsimp only [c]
    rw [if_neg (by tauto), if_neg (by tauto), if_neg h5, if_neg h6, if_neg h7, if_neg h8, dif_pos he]
  refine ⟨c, fun v => ?_⟩
  by_cases hv : v ∈ fc.verts
  · simp only [FourCycleData.verts, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨wa, by rw [hinc.1, image_insert, image_insert, image_singleton, hca, hcab, hcda]; exact ha_u⟩
    · exact ⟨wb, by rw [hinc.2.1, image_insert, image_insert, image_singleton, hcb, hcab, hcbc]; exact hb_u⟩
    · exact ⟨wc, by rw [hinc.2.2.1, image_insert, image_insert, image_singleton, hcc, hcbc, hccd]; exact hc_u⟩
    · exact ⟨wd, by rw [hinc.2.2.2, image_insert, image_insert, image_singleton, hcd, hccd, hcda]; exact hd_u⟩
  · obtain ⟨wu, hwu⟩ := hc1 ⟨v, hv⟩
    refine ⟨wu, ?_⟩
    rw [← hwu]
    ext col
    simp only [mem_image, incEdges, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨e, hev, rfl⟩
      by_cases h8 : e ∈ ({fc.ea, fc.eb, fc.ec, fc.ed, fc.eab, fc.ebc, fc.ecd, fc.eda} : Finset E)
      · simp only [mem_insert, mem_singleton] at h8
        rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hv' : v = fc.a' := by rw [fc.hea, Sym2.mem_iff] at hev; rcases hev with rfl | rfl; exact absurd (by simp [FourCycleData.verts]) hv; rfl
          exact ⟨Sum.inl 0, by simp [smoothFourCycle, Sym2.mem_iff, Subtype.ext_iff, hv'], hca.symm⟩
        · have hv' : v = fc.b' := by rw [fc.heb, Sym2.mem_iff] at hev; rcases hev with rfl | rfl; exact absurd (by simp [FourCycleData.verts]) hv; rfl
          exact ⟨Sum.inl 1, by simp [smoothFourCycle, Sym2.mem_iff, Subtype.ext_iff, hv'], hcb.symm⟩
        · have hv' : v = fc.c' := by rw [fc.hec, Sym2.mem_iff] at hev; rcases hev with rfl | rfl; exact absurd (by simp [FourCycleData.verts]) hv; rfl
          exact ⟨Sum.inl 1, by simp [smoothFourCycle, Sym2.mem_iff, Subtype.ext_iff, hv'], hcc.symm⟩
        · have hv' : v = fc.d' := by rw [fc.hed, Sym2.mem_iff] at hev; rcases hev with rfl | rfl; exact absurd (by simp [FourCycleData.verts]) hv; rfl
          exact ⟨Sum.inl 0, by simp [smoothFourCycle, Sym2.mem_iff, Subtype.ext_iff, hv'], hcd.symm⟩
        · rw [fc.heab, Sym2.mem_iff] at hev; rcases hev with rfl | rfl <;> exact absurd (by simp [FourCycleData.verts]) hv
        · rw [fc.hebc, Sym2.mem_iff] at hev; rcases hev with rfl | rfl <;> exact absurd (by simp [FourCycleData.verts]) hv
        · rw [fc.hecd, Sym2.mem_iff] at hev; rcases hev with rfl | rfl <;> exact absurd (by simp [FourCycleData.verts]) hv
        · rw [fc.heda, Sym2.mem_iff] at hev; rcases hev with rfl | rfl <;> exact absurd (by simp [FourCycleData.verts]) hv
      · have hall := fc_outside_of_not8 M hcub hsimp fc e h8
        exact ⟨Sum.inr ⟨e, hall⟩, (mem_liftSym2 hall ⟨v, hv⟩).mpr hev, (hcout e hall).symm⟩
    · rintro ⟨e, hev, rfl⟩
      cases e with
      | inl i =>
        fin_cases i
        · have hv' : v = fc.a' ∨ v = fc.d' := by
            have := hev; simp only [smoothFourCycle, Sym2.mem_iff, Subtype.ext_iff] at this; exact this
          rcases hv' with rfl | rfl
          · exact ⟨fc.ea, by rw [fc.hea]; simp, hca⟩
          · exact ⟨fc.ed, by rw [fc.hed]; simp, hcd⟩
        · have hv' : v = fc.b' ∨ v = fc.c' := by
            have := hev; simp only [smoothFourCycle, Sym2.mem_iff, Subtype.ext_iff] at this; exact this
          rcases hv' with rfl | rfl
          · exact ⟨fc.eb, by rw [fc.heb]; simp, hcb⟩
          · exact ⟨fc.ec, by rw [fc.hec]; simp, hcc⟩
      | inr e' =>
        exact ⟨e'.1, (mem_liftSym2 e'.2 ⟨v, hv⟩).mp hev, hcout e'.1 e'.2⟩

/-- Classification of bridgeless cubic multigraphs on 12 vertices. -/
lemma cubic_twelve_classify {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (hcard : Fintype.card V = 12) (hcub : IsCubic M) (hno1 : NoOneCut M) :
    Has3EC M ∨
    (∃ T : Finset V, T.Nonempty ∧ Tᶜ.Nonempty ∧ cutEdges M T = ∅) ∨
    (∃ T : Finset V, T.card = 10 ∧ Tᶜ.card = 2 ∧ (cutEdges M T).card = 2) ∨
    ((∀ e1 e2 : E, M.ends e1 = M.ends e2 → e1 = e2) ∧
      ∃ T : Finset V, T.card = 9 ∧ Tᶜ.card = 3 ∧ (cutEdges M T).card = 3 ∧
        IsPetersenIso (contractSide M T)) := by
  by_cases h0cut : ∃ T : Finset V, T.Nonempty ∧ Tᶜ.Nonempty ∧ cutEdges M T = ∅
  · exact Or.inr (Or.inl h0cut)
  have hno0 : ∀ T : Finset V, T.Nonempty → Tᶜ.Nonempty → cutEdges M T ≠ ∅ :=
    fun T h1 h2 h3 => h0cut ⟨T, h1, h2, h3⟩
  by_cases h2cut : ∃ T : Finset V, T.Nonempty ∧ Tᶜ.Nonempty ∧ (cutEdges M T).card = 2
  · obtain ⟨T, hTne, hTcne, h2⟩ := h2cut
    obtain ⟨e1, e2, he12, hcut_eq⟩ := Finset.card_eq_two.mp h2
    obtain ⟨u1, hu1, v1, hv1, he1⟩ := (mem_cutEdges_iff M T e1).mp (by rw [hcut_eq]; simp)
    obtain ⟨u2, hu2, v2, hv2, he2⟩ := (mem_cutEdges_iff M T e2).mp (by rw [hcut_eq]; simp)
    obtain ⟨hu12, hv12⟩ := two_cut_distinct_ends M hcub hno1 T he12 hcut_eq hu1 hu2 hv1 hv2 he1 he2
    have hp1 := sideTwoCut_props M hcub hno1 T he12 hcut_eq hu1 hu2 hv1 hv2 he1 he2 hu12
    have hp2 := sideTwoCut_props M hcub hno1 Tᶜ he12 (by rw [cutEdges_compl]; exact hcut_eq)
      (mem_compl.mpr hv1) (mem_compl.mpr hv2) (by simpa using hu1) (by simpa using hu2)
      (by rw [he1, Sym2.eq_swap]) (by rw [he2, Sym2.eq_swap]) hv12
    have hev1 : Even T.card := (Fintype.card_coe T) ▸ even_card_of_isCubic _ hp1.1
    have hev2 : Even Tᶜ.card := (Fintype.card_coe Tᶜ) ▸ even_card_of_isCubic _ hp2.1
    have hcomp := card_compl T
    have hTp : 0 < T.card := Finset.card_pos.mpr hTne
    have hTcp : 0 < Tᶜ.card := Finset.card_pos.mpr hTcne
    rw [Nat.even_iff] at hev1 hev2
    by_cases h10 : T.card = 10
    · exact Or.inr (Or.inr (Or.inl ⟨T, h10, by omega, h2⟩))
    by_cases h10c : Tᶜ.card = 10
    · exact Or.inr (Or.inr (Or.inl ⟨Tᶜ, h10c, by rw [compl_compl]; omega, by rw [cutEdges_compl]; exact h2⟩))
    exact Or.inl (glue_two_cut_3EC M T hcut_eq hu1 hu2 hv1 hv2 he1 he2 hu12 hv12
      (cubic_le_eight_has3EC T.card (by omega) _ _ _ (Fintype.card_coe T) hp1.1 hp1.2)
      (cubic_le_eight_has3EC Tᶜ.card (by omega) _ _ _ (Fintype.card_coe Tᶜ) hp2.1 hp2.2))
  have hno2 : ∀ T : Finset V, T.Nonempty → Tᶜ.Nonempty → (cutEdges M T).card ≠ 2 :=
    fun T h1 h2 h3 => h2cut ⟨T, h1, h2, h3⟩
  have hsimp := simple_of_no_small_cuts M hcub hno1 hno0 hno2 (by omega)
  by_cases h3cut : ∃ T : Finset V, 2 ≤ T.card ∧ 2 ≤ Tᶜ.card ∧ (cutEdges M T).card = 3
  · obtain ⟨T, hT2, hTc2, h3⟩ := h3cut
    have hp1 := contractSide_props M hcub hno1 T h3
    have hp2 := contractSide_props M hcub hno1 Tᶜ (by rw [cutEdges_compl]; exact h3)
    have hc1 : Fintype.card (Option {v : V // v ∈ T}) = T.card + 1 := by
      rw [Fintype.card_option, Fintype.card_coe]
    have hc2 : Fintype.card (Option {v : V // v ∈ Tᶜ}) = Tᶜ.card + 1 := by
      rw [Fintype.card_option, Fintype.card_coe]
    have hev1 : Even (T.card + 1) := hc1 ▸ even_card_of_isCubic _ hp1.1
    have hev2 : Even (Tᶜ.card + 1) := hc2 ▸ even_card_of_isCubic _ hp2.1
    have hcomp := card_compl T
    rw [Nat.even_iff] at hev1 hev2
    by_cases h9 : T.card = 9
    · rcases cubic_ten_has3EC_or_petersen (contractSide M T) (by omega) hp1.1 hp1.2 with h3T | hpetT
      · exact Or.inl (glue_three_cut_3EC M T h3 h3T
          (cubic_le_eight_has3EC (Tᶜ.card + 1) (by omega) _ _ _ hc2 hp2.1 hp2.2))
      · exact Or.inr (Or.inr (Or.inr ⟨hsimp, T, h9, by omega, h3, hpetT⟩))
    by_cases h9c : Tᶜ.card = 9
    · rcases cubic_ten_has3EC_or_petersen (contractSide M Tᶜ) (by omega) hp2.1 hp2.2 with h3Tc | hpetTc
      · exact Or.inl (glue_three_cut_3EC M T h3
          (cubic_le_eight_has3EC (T.card + 1) (by omega) _ _ _ hc1 hp1.1 hp1.2) h3Tc)
      · exact Or.inr (Or.inr (Or.inr ⟨hsimp, Tᶜ, h9c, by rw [compl_compl]; omega,
          by rw [cutEdges_compl]; exact h3, hpetTc⟩))
    exact Or.inl (glue_three_cut_3EC M T h3
      (cubic_le_eight_has3EC (T.card + 1) (by omega) _ _ _ hc1 hp1.1 hp1.2)
      (cubic_le_eight_has3EC (Tᶜ.card + 1) (by omega) _ _ _ hc2 hp2.1 hp2.2))
  have hno3 : ∀ T : Finset V, 2 ≤ T.card → 2 ≤ Tᶜ.card → (cutEdges M T).card ≠ 3 :=
    fun T h1 h2 h3 => h3cut ⟨T, h1, h2, h3⟩
  have htf := triangle_free_of_no_small_cuts M hcub hno1 hno0 hno2 hno3 (by omega)
  by_cases h4cyc : ∃ a b c d : V,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      adjM M a b ∧ adjM M b c ∧ adjM M c d ∧ adjM M d a
  · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ⟨eab, heab⟩, ⟨ebc, hebc⟩, ⟨ecd, hecd⟩, ⟨eda, heda⟩⟩ := h4cyc
    obtain ⟨fc⟩ := mkFourCycleData M hcub hsimp htf hab hac had hbc hbd hcd heab hebc hecd heda
    have hcub' := smoothFourCycle_isCubic M hcub hsimp fc
    have hno1' := smoothFourCycle_noOneCut M hcub hno1 hsimp hno2 hno3 fc
    have hc' : Fintype.card {v : V // v ∉ fc.verts} = 8 := by
      rw [card_compl_fourCycle_verts fc, hcard]
    exact Or.inl (lift_four_cycle_3EC M hcub hsimp fc
      (cubic_le_eight_has3EC 8 (by omega) _ _ _ hc' hcub' hno1'))
  · push Not at h4cyc
    have hG := cubicGirth5V_of_mgraph M hcub hsimp htf h4cyc
    obtain ⟨col, hcol⟩ := G5.girth5_even_ge12 hG (Or.inl hcard) allKernelCerts
    exact Or.inl (has3EC_of_sym2_col M col hcol)

/-- Case 2 of 4-cycle lifting on 16 vertices: `S1 = smoothFourCycle M fc` has a 0-edge-cut. -/
lemma lift_four_cycle_zero_cut_12 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (hcub : IsCubic M)
    (hsimp : ∀ e1 e2 : E, M.ends e1 = M.ends e2 → e1 = e2)
    (hno0 : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → cutEdges M S ≠ ∅)
    (fc : FourCycleData M)
    (hcub1 : IsCubic (smoothFourCycle M fc)) (hno1_1 : NoOneCut (smoothFourCycle M fc))
    (hcard1 : Fintype.card {v : V // v ∉ fc.verts} = 12)
    (T : Finset {v : V // v ∉ fc.verts}) (hTne : T.Nonempty) (hTcne : Tᶜ.Nonempty)
    (hcut0 : cutEdges (smoothFourCycle M fc) T = ∅) :
    HasPetCol M := by
  let S1 := smoothFourCycle M fc
  have hcut0c : cutEdges S1 Tᶜ = ∅ := by rw [cutEdges_compl]; exact hcut0
  have hp1 := restrictZeroCut_props S1 T hcut0 hcub1 hno1_1
  have hp2 := restrictZeroCut_props S1 Tᶜ hcut0c hcub1 hno1_1
  have hTle : T.card ≤ 14 := by have := Finset.card_le_univ T; omega
  have hTcle : Tᶜ.card ≤ 14 := by have := Finset.card_le_univ Tᶜ; omega
  obtain ⟨cT, hcT⟩ := cubic_le_fourteen_hasPetCol T.card hTle _ _ _ (Fintype.card_coe T) hp1.1 hp1.2
  obtain ⟨cTc, hcTc⟩ := cubic_le_fourteen_hasPetCol Tᶜ.card hTcle _ _ _ (Fintype.card_coe Tᶜ) hp2.1 hp2.2
  -- Show any nonempty side U with cutEdges S1 U = ∅ must hit {a', b', c', d'}
  have hhits : ∀ U : Finset {v : V // v ∉ fc.verts}, U.Nonempty → cutEdges S1 U = ∅ →
      ⟨fc.a', fc.ha'_out⟩ ∈ U ∨ ⟨fc.b', fc.hb'_out⟩ ∈ U ∨ ⟨fc.c', fc.hc'_out⟩ ∈ U ∨ ⟨fc.d', fc.hd'_out⟩ ∈ U := by
    intro U hUne hU0
    by_contra hnone
    push Not at hnone
    obtain ⟨haU, hbU, hcU, hdU⟩ := hnone
    let UM : Finset V := U.image Subtype.val
    have hUMne : UM.Nonempty := hUne.image _
    have hUMcne : UMᶜ.Nonempty := ⟨fc.a, mem_compl.mpr (by
      intro hm; rcases mem_image.mp hm with ⟨x, _, hxa⟩
      exact x.2 (hxa ▸ by simp [FourCycleData.verts]))⟩
    apply hno0 UM hUMne hUMcne
    ext e
    simp only [Finset.notMem_empty, iff_false]
    intro hec
    obtain ⟨u, huM, w, hwM, heuw⟩ := (mem_cutEdges_iff M UM e).mp hec
    obtain ⟨u', hu'U, rfl⟩ := mem_image.mp huM
    by_cases hwv : w ∈ fc.verts
    · have hu_in : u' = ⟨fc.a', fc.ha'_out⟩ ∨ u' = ⟨fc.b', fc.hb'_out⟩ ∨ u' = ⟨fc.c', fc.hc'_out⟩ ∨ u' = ⟨fc.d', fc.hd'_out⟩ := by
        have he8 : e ∈ ({fc.ea, fc.eb, fc.ec, fc.ed, fc.eab, fc.ebc, fc.ecd, fc.eda} : Finset E) := by
          by_contra hnot8
          exact fc_outside_of_not8 M hcub hsimp fc e hnot8 w (by rw [heuw]; simp) hwv
        simp only [mem_insert, mem_singleton] at he8
        rcases he8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [fc.hea, Sym2.eq_iff] at heuw; rcases heuw with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd (h1 ▸ by simp [FourCycleData.verts]) u'.2
          · exact Or.inl (Subtype.ext h2.symm)
        · rw [fc.heb, Sym2.eq_iff] at heuw; rcases heuw with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd (h1 ▸ by simp [FourCycleData.verts]) u'.2
          · exact Or.inr (Or.inl (Subtype.ext h2.symm))
        · rw [fc.hec, Sym2.eq_iff] at heuw; rcases heuw with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd (h1 ▸ by simp [FourCycleData.verts]) u'.2
          · exact Or.inr (Or.inr (Or.inl (Subtype.ext h2.symm)))
        · rw [fc.hed, Sym2.eq_iff] at heuw; rcases heuw with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd (h1 ▸ by simp [FourCycleData.verts]) u'.2
          · exact Or.inr (Or.inr (Or.inr (Subtype.ext h2.symm)))
        · rw [fc.heab, Sym2.eq_iff] at heuw; rcases heuw with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd (h1 ▸ by simp [FourCycleData.verts]) u'.2
          · exact absurd (h2 ▸ by simp [FourCycleData.verts]) u'.2
        · rw [fc.hebc, Sym2.eq_iff] at heuw; rcases heuw with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd (h1 ▸ by simp [FourCycleData.verts]) u'.2
          · exact absurd (h2 ▸ by simp [FourCycleData.verts]) u'.2
        · rw [fc.hecd, Sym2.eq_iff] at heuw; rcases heuw with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd (h1 ▸ by simp [FourCycleData.verts]) u'.2
          · exact absurd (h2 ▸ by simp [FourCycleData.verts]) u'.2
        · rw [fc.heda, Sym2.eq_iff] at heuw; rcases heuw with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd (h1 ▸ by simp [FourCycleData.verts]) u'.2
          · exact absurd (h2 ▸ by simp [FourCycleData.verts]) u'.2
      rcases hu_in with rfl | rfl | rfl | rfl <;> tauto
    · have hall : ∀ z ∈ M.ends e, z ∉ fc.verts := by
        intro z hz; rw [heuw, Sym2.mem_iff] at hz; rcases hz with rfl | rfl; exact u'.2; exact hwv
      let w' : {v : V // v ∉ fc.verts} := ⟨w, hwv⟩
      have hw'U : w' ∉ U := fun hm => hwM (mem_image.mpr ⟨w', hm, rfl⟩)
      have heS1 : S1.ends (Sum.inr ⟨e, hall⟩) = s(u', w') := by
        apply Sym2.map.injective Subtype.val_injective
        change Sym2.map Subtype.val (liftSym2 hall) = Sym2.map Subtype.val s(u', w')
        rw [map_val_liftSym2, Sym2.map_mk]; exact heuw
      have hmem : Sum.inr ⟨e, hall⟩ ∈ cutEdges S1 U :=
        (mem_cutEdges_iff S1 U _).mpr ⟨u', hu'U, w', hw'U, heS1⟩
      rw [hU0] at hmem; simp at hmem
  -- endpoints of Sum.inl 0 and Sum.inl 1 each stay on one side of T
  have h0same : ⟨fc.a', fc.ha'_out⟩ ∈ T ↔ ⟨fc.d', fc.hd'_out⟩ ∈ T :=
    endpoints_same_side S1 T (by rw [hcut0]; simp) (rfl : S1.ends (Sum.inl 0) = s(⟨fc.a', fc.ha'_out⟩, ⟨fc.d', fc.hd'_out⟩))
  have h1same : ⟨fc.b', fc.hb'_out⟩ ∈ T ↔ ⟨fc.c', fc.hc'_out⟩ ∈ T :=
    endpoints_same_side S1 T (by rw [hcut0]; simp) (rfl : S1.ends (Sum.inl 1) = s(⟨fc.b', fc.hb'_out⟩, ⟨fc.c', fc.hc'_out⟩))
  have hT_hit := hhits T hTne hcut0
  have hTc_hit := hhits Tᶜ hTcne hcut0c
  -- Helper: glue cT and fe ∘ cTc when Sum.inl 0 touches T and Sum.inl 1 touches Tᶜ (or vice versa)
  have hglue_gen : ∀ (eT eTc : Fin 2 ⊕ {e : E // ∀ w ∈ M.ends e, w ∉ fc.verts}),
      ((eT = Sum.inl 0 ∧ eTc = Sum.inl 1) ∨ (eT = Sum.inl 1 ∧ eTc = Sum.inl 0)) →
      (∃ u ∈ T, u ∈ S1.ends eT) → (∃ u ∈ Tᶜ, u ∈ S1.ends eTc) → HasPetCol M := by
    intro eT eTc hpair hT_e hTc_e
    let x := cT ⟨eT, hT_e⟩
    let y := cTc ⟨eTc, hTc_e⟩
    obtain ⟨fe, fv, hfe_eq, hfe_star⟩ := pAut_edge y x
    let c1 : (Fin 2 ⊕ {e : E // ∀ w ∈ M.ends e, w ∉ fc.verts}) → Fin 15 := fun e =>
      if h : ∃ u ∈ T, u ∈ S1.ends e then cT ⟨e, h⟩
      else
        have h' : ∃ u ∈ Tᶜ, u ∈ S1.ends e := by
          obtain ⟨a, b, _, hab⟩ := ends_eq_pair S1 e
          have haT : a ∉ T := fun ha => h ⟨a, ha, by rw [hab]; simp⟩
          exact ⟨a, mem_compl.mpr haT, by rw [hab]; simp⟩
        fe (cTc ⟨e, h'⟩)
    have hc1_T : c1 eT = x := by dsimp only [c1]; rw [dif_pos hT_e]
    have hnotT_Tc : ¬ (∃ u ∈ T, u ∈ S1.ends eTc) := by
      rintro ⟨u, huT, hue⟩
      obtain ⟨v, hvTc, hve⟩ := hTc_e
      obtain ⟨a, b, _, hab⟩ := ends_eq_pair S1 eTc
      have hsame := endpoints_same_side S1 T (by rw [hcut0]; simp) hab
      rw [hab, Sym2.mem_iff] at hue hve
      have hvT : v ∈ T := by rcases hue with rfl | rfl <;> rcases hve with rfl | rfl; exact huT; exact hsame.mp huT; exact hsame.mpr huT; exact huT
      exact (mem_compl.mp hvTc) hvT
    have hc1_Tc : c1 eTc = x := by
      dsimp only [c1]; rw [dif_neg hnotT_Tc]; exact hfe_eq
    have hgood_pair : pBadPair (c1 (Sum.inl 0)) (c1 (Sum.inl 1)) = false := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hc1_T, hc1_Tc]; exact pGood_self x
      · rw [hc1_T, hc1_Tc]; exact pGood_self x
    apply lift_four_cycle_good_PetCol M hcub hsimp fc c1 _ hgood_pair
    intro u
    by_cases hu : u ∈ T
    · obtain ⟨w, hw⟩ := hcT ⟨u, hu⟩
      refine ⟨w, ?_⟩
      rw [← hw]; ext col; simp only [mem_image, incEdges, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨e, heu, rfl⟩
        have hT : ∃ z ∈ T, z ∈ S1.ends e := ⟨u, hu, heu⟩
        exact ⟨⟨e, hT⟩, (mem_restrictZeroCut_ends S1 T hcut0 ⟨e, hT⟩ ⟨u, hu⟩).mpr heu, by dsimp only [c1]; rw [dif_pos hT]⟩
      · rintro ⟨e, heu, rfl⟩
        exact ⟨e.1, (mem_restrictZeroCut_ends S1 T hcut0 e ⟨u, hu⟩).mp heu, by dsimp only [c1]; rw [dif_pos e.2]⟩
    · have huc : u ∈ Tᶜ := mem_compl.mpr hu
      obtain ⟨w, hw⟩ := hcTc ⟨u, huc⟩
      refine ⟨fv w, ?_⟩
      rw [← hfe_star w, ← hw, Finset.image_image]
      ext col; simp only [mem_image, incEdges, mem_filter, mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨e, heu, rfl⟩
        have hTc : ∃ z ∈ Tᶜ, z ∈ S1.ends e := ⟨u, huc, heu⟩
        have hnotT : ¬ (∃ z ∈ T, z ∈ S1.ends e) := by
          rintro ⟨z, hzT, hze⟩
          obtain ⟨a, b, _, hab⟩ := ends_eq_pair S1 e
          have hsame := endpoints_same_side S1 T (by rw [hcut0]; simp) hab
          rw [hab, Sym2.mem_iff] at heu hze
          exact hu (by rcases heu with rfl | rfl <;> rcases hze with rfl | rfl; exact hzT; exact hsame.mpr hzT; exact hsame.mp hzT; exact hzT)
        exact ⟨⟨e, hTc⟩, (mem_restrictZeroCut_ends S1 Tᶜ hcut0c ⟨e, hTc⟩ ⟨u, huc⟩).mpr heu, by dsimp only [c1]; rw [dif_neg hnotT]⟩
      · rintro ⟨e, heu, rfl⟩
        have heu' := (mem_restrictZeroCut_ends S1 Tᶜ hcut0c e ⟨u, huc⟩).mp heu
        have hnotT : ¬ (∃ z ∈ T, z ∈ S1.ends e.1) := by
          rintro ⟨z, hzT, hze⟩
          obtain ⟨a, b, _, hab⟩ := ends_eq_pair S1 e.1
          have hsame := endpoints_same_side S1 T (by rw [hcut0]; simp) hab
          rw [hab, Sym2.mem_iff] at heu' hze
          exact hu (by rcases heu' with rfl | rfl <;> rcases hze with rfl | rfl; exact hzT; exact hsame.mpr hzT; exact hsame.mp hzT; exact hzT)
        exact ⟨e.1, heu', by dsimp only [c1]; rw [dif_neg hnotT]⟩
  by_cases haT : ⟨fc.a', fc.ha'_out⟩ ∈ T
  · have hdT : ⟨fc.d', fc.hd'_out⟩ ∈ T := h0same.mp haT
    have hbTc : ⟨fc.b', fc.hb'_out⟩ ∈ Tᶜ := by
      simp only [mem_compl] at hTc_hit ⊢
      rcases hTc_hit with h | h | h | h
      · exact absurd haT h
      · exact h
      · exact fun hb => h (h1same.mp hb)
      · exact absurd hdT h
    have hcTc' : ⟨fc.c', fc.hc'_out⟩ ∈ Tᶜ := by
      rw [mem_compl] at hbTc ⊢; exact fun hc => hbTc (h1same.mpr hc)
    exact hglue_gen (Sum.inl 0) (Sum.inl 1) (Or.inl ⟨rfl, rfl⟩)
      ⟨⟨fc.a', fc.ha'_out⟩, haT, by simp [S1, smoothFourCycle]⟩
      ⟨⟨fc.b', fc.hb'_out⟩, hbTc, by simp [S1, smoothFourCycle]⟩
  · have hdT : ⟨fc.d', fc.hd'_out⟩ ∉ T := fun hd => haT (h0same.mpr hd)
    have hbT : ⟨fc.b', fc.hb'_out⟩ ∈ T := by
      rcases hT_hit with h | h | h | h
      · exact absurd h haT
      · exact h
      · exact h1same.mpr h
      · exact absurd h hdT
    exact hglue_gen (Sum.inl 1) (Sum.inl 0) (Or.inr ⟨rfl, rfl⟩)
      ⟨⟨fc.b', fc.hb'_out⟩, hbT, by simp [S1, smoothFourCycle]⟩
      ⟨⟨fc.a', fc.ha'_out⟩, mem_compl.mpr haT, by simp [S1, smoothFourCycle]⟩

/-- Case 3 of 4-cycle lifting on 16 vertices: `S1 = smoothFourCycle M fc` has a 2-cut with `|T| = 10, |Tᶜ| = 2`. -/
lemma lift_four_cycle_two_cut_12 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (hcub : IsCubic M)
    (hsimp : ∀ e1 e2 : E, M.ends e1 = M.ends e2 → e1 = e2)
    (fc : FourCycleData M)
    (hcub1 : IsCubic (smoothFourCycle M fc)) (hno1_1 : NoOneCut (smoothFourCycle M fc))
    (T : Finset {v : V // v ∉ fc.verts}) (hT10 : T.card = 10) (hTc2 : Tᶜ.card = 2)
    (hcut2 : (cutEdges (smoothFourCycle M fc) T).card = 2) :
    HasPetCol M := by
  let S1 := smoothFourCycle M fc
  obtain ⟨f1, f2, hf12, hcut_eq⟩ := Finset.card_eq_two.mp hcut2
  obtain ⟨u1, hu1, w1, hw1, hf1⟩ := (mem_cutEdges_iff S1 T f1).mp (by rw [hcut_eq]; simp)
  obtain ⟨u2, hu2, w2, hw2, hf2⟩ := (mem_cutEdges_iff S1 T f2).mp (by rw [hcut_eq]; simp)
  obtain ⟨hu12, hw12⟩ := two_cut_distinct_ends S1 hcub1 hno1_1 T hf12 hcut_eq hu1 hu2 hw1 hw2 hf1 hf2
  have hp1 := sideTwoCut_props S1 hcub1 hno1_1 T hf12 hcut_eq hu1 hu2 hw1 hw2 hf1 hf2 hu12
  obtain ⟨cT, hcT⟩ := cubic_le_fourteen_hasPetCol 10 (by omega) _ _ _ (by rw [Fintype.card_coe]; exact hT10) hp1.1 hp1.2
  have hTc_eq : Tᶜ = {w1, w2} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact mem_compl.mpr ‹_›
    · rw [card_pair hw12, hTc2]
  have hf1_inc : f1 ∈ incEdges S1 w1 := mem_filter.mpr ⟨mem_univ _, by rw [hf1]; simp⟩
  have herase_card : ((incEdges S1 w1).erase f1).card = 2 := by
    rw [card_erase_of_mem hf1_inc]; have hdeg : (incEdges S1 w1).card = 3 := hcub1 w1; omega
  obtain ⟨g1, g2, hg12, hg_eq⟩ := Finset.card_eq_two.mp herase_card
  have hg_props : ∀ g ∈ ({g1, g2} : Finset _), g ≠ f1 ∧ g ≠ f2 ∧ S1.ends g = s(w1, w2) := by
    intro g hg
    have hgm : g ∈ (incEdges S1 w1).erase f1 := by rw [hg_eq]; exact hg
    have hgf1 : g ≠ f1 := (mem_erase.mp hgm).1
    have hgw1 : w1 ∈ S1.ends g := (mem_filter.mp (mem_erase.mp hgm).2).2
    have hgf2 : g ≠ f2 := by
      rintro rfl; rw [hf2, Sym2.mem_iff] at hgw1
      rcases hgw1 with h | h
      · exact hw1 (h ▸ hu2)
      · exact hw12 h
    have hnotc : g ∉ cutEdges S1 T := by rw [hcut_eq]; simp [hgf1, hgf2]
    obtain ⟨y, hyw1, hgy⟩ := ends_eq_of_mem S1 hgw1
    have hyT : y ∉ T := fun hy => hnotc ((mem_cutEdges_iff S1 T g).mpr ⟨y, hy, w1, hw1, by rw [hgy, Sym2.eq_swap]⟩)
    have hyTc : y ∈ Tᶜ := mem_compl.mpr hyT
    rw [hTc_eq, mem_insert, mem_singleton] at hyTc
    rcases hyTc with rfl | rfl
    · exact absurd rfl hyw1
    · exact ⟨hgf1, hgf2, hgy⟩
  obtain ⟨hg1f1, hg1f2, hg1_ends⟩ := hg_props g1 (by simp)
  obtain ⟨hg2f1, hg2f2, hg2_ends⟩ := hg_props g2 (by simp)
  have hinc_w1 : incEdges S1 w1 = {f1, g1, g2} := by
    rw [← Finset.insert_erase hf1_inc, hg_eq]
  have hinc_w2 : incEdges S1 w2 = {f2, g1, g2} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro g hg; simp only [mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, by rw [hf2]; simp⟩
      · exact mem_filter.mpr ⟨mem_univ _, by rw [hg1_ends]; simp⟩
      · exact mem_filter.mpr ⟨mem_univ _, by rw [hg2_ends]; simp⟩
    · rw [card_insert_of_notMem (by simp [hg1f2.symm, hg2f2.symm]), card_pair hg12]
      have hdeg : (incEdges S1 w2).card = 3 := hcub1 w2; omega
  -- At least one of g1, g2 is Sum.inl (since M is simple)
  have hex_inl : (g1 = Sum.inl 0 ∨ g1 = Sum.inl 1) ∨ (g2 = Sum.inl 0 ∨ g2 = Sum.inl 1) := by
    by_contra hnot
    push Not at hnot
    cases g1 with
    | inl i => fin_cases i <;> tauto
    | inr e1' =>
      cases g2 with
      | inl i => fin_cases i <;> tauto
      | inr e2' =>
        have hm1 : M.ends e1'.1 = s(w1.1, w2.1) := by
          have := congrArg (Sym2.map Subtype.val) hg1_ends
          simpa [S1, smoothFourCycle, map_val_liftSym2, Sym2.map_mk] using this
        have hm2 : M.ends e2'.1 = s(w1.1, w2.1) := by
          have := congrArg (Sym2.map Subtype.val) hg2_ends
          simpa [S1, smoothFourCycle, map_val_liftSym2, Sym2.map_mk] using this
        have heq : e1' = e2' := Subtype.ext (hsimp e1'.1 e2'.1 (hm1.trans hm2.symm))
        exact hg12 (congrArg Sum.inr heq)
  -- Helper given e_in, e_par with {e_in, e_par} = {g1, g2} and e_in in {Sum.inl 0, Sum.inl 1}
  have hfinish : ∀ e_in e_par,
      ({e_in, e_par} : Finset _) = {g1, g2} → e_in ≠ e_par →
      (e_in = Sum.inl 0 ∨ e_in = Sum.inl 1) → HasPetCol M := by
    intro e_in e_par hpair hne_ip hin_01
    have hein_props : e_in ≠ f1 ∧ e_in ≠ f2 ∧ S1.ends e_in = s(w1, w2) := by
      have : e_in ∈ ({g1, g2} : Finset _) := by rw [← hpair]; simp
      exact hg_props e_in this
    have hepar_props : e_par ≠ f1 ∧ e_par ≠ f2 ∧ S1.ends e_par = s(w1, w2) := by
      have : e_par ∈ ({g1, g2} : Finset _) := by rw [← hpair]; simp
      exact hg_props e_par this
    let e_other : (Fin 2 ⊕ {e : E // ∀ w ∈ M.ends e, w ∉ fc.verts}) :=
      if e_in = Sum.inl 0 then Sum.inl 1 else Sum.inl 0
    let z : Fin 15 := cT none
    let x : Fin 15 := if h : ∀ w ∈ S1.ends e_other, w ∈ T then cT (some ⟨e_other, h⟩) else z
    obtain ⟨w_star, a, b, hstar, hza, hzb, hab, hgood_xa⟩ := pGood_exists_adj_edge x z
    let c1 : (Fin 2 ⊕ {e : E // ∀ w ∈ M.ends e, w ∉ fc.verts}) → Fin 15 := fun e =>
      if e = f1 ∨ e = f2 then z
      else if h : ∀ w ∈ S1.ends e, w ∈ T then cT (some ⟨e, h⟩)
      else if e = e_in then a
      else b
    have hnot_int_T : ∀ e, (∀ w ∈ S1.ends e, w ∈ T) → ¬ (e = f1 ∨ e = f2) := by
      rintro e he (rfl | rfl)
      · exact hw1 (he w1 (by rw [hf1]; simp))
      · exact hw2 (he w2 (by rw [hf2]; simp))
    have hc1_ein : c1 e_in = a := by
      dsimp only [c1]
      rw [if_neg (by rintro (h | h); exact hein_props.1 h; exact hein_props.2.1 h), dif_neg (fun h => hw1 (h w1 (by rw [hein_props.2.2]; simp))), if_pos rfl]
    have hc1_epar : c1 e_par = b := by
      dsimp only [c1]
      rw [if_neg (by rintro (h | h); exact hepar_props.1 h; exact hepar_props.2.1 h), dif_neg (fun h => hw1 (h w1 (by rw [hepar_props.2.2]; simp))), if_neg hne_ip.symm]
    have hc1_f1 : c1 f1 = z := by dsimp only [c1]; rw [if_pos (Or.inl rfl)]
    have hc1_f2 : c1 f2 = z := by dsimp only [c1]; rw [if_pos (Or.inr rfl)]
    have hgood_pair : pBadPair (c1 (Sum.inl 0)) (c1 (Sum.inl 1)) = false := by
      have hpair_bad : pBadPair (c1 e_other) (c1 e_in) = false := by
        rw [hc1_ein]
        by_cases hothT : ∀ w ∈ S1.ends e_other, w ∈ T
        · have hc1_oth : c1 e_other = x := by
            dsimp only [c1, x]; rw [if_neg (hnot_int_T e_other hothT), dif_pos hothT, dif_pos hothT]
          rw [hc1_oth]; exact hgood_xa
        · have hmem_star : c1 e_other ∈ pStar w_star := by
            rw [← hstar]; dsimp only [c1]
            by_cases h12 : e_other = f1 ∨ e_other = f2
            · rw [if_pos h12]; simp
            · rw [if_neg h12, dif_neg hothT]
              by_cases hEq : e_other = e_in
              · rw [if_pos hEq]; simp
              · rw [if_neg hEq]; simp
          exact pGood_of_same_star w_star (c1 e_other) a hmem_star (by rw [← hstar]; simp)
      rcases hin_01 with h0 | h1
      · have hoth : e_other = Sum.inl 1 := by dsimp only [e_other]; rw [if_pos h0]
        rw [← h0, ← hoth, pBadPair_symm]; exact hpair_bad
      · have hoth : e_other = Sum.inl 0 := by dsimp only [e_other]; rw [if_neg (by rw [h1]; intro hc; cases hc)]
        rw [← h1, ← hoth]; exact hpair_bad
    apply lift_four_cycle_good_PetCol M hcub hsimp fc c1 _ hgood_pair
    intro v
    by_cases hv : v ∈ T
    · obtain ⟨w, hw⟩ := hcT ⟨v, hv⟩
      refine ⟨w, ?_⟩
      rw [← hw]; ext col; simp only [mem_image, incEdges, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨e, hev, rfl⟩
        by_cases he12 : e = f1 ∨ e = f2
        · rcases he12 with rfl | rfl
          · have hvu : v = u1 := by
              rw [hf1, Sym2.mem_iff] at hev; rcases hev with rfl | rfl; rfl; exact absurd hv hw1
            exact ⟨none, by simp [sideTwoCut, Sym2.mem_iff, Subtype.ext_iff, hvu], hc1_f1.symm⟩
          · have hvu : v = u2 := by
              rw [hf2, Sym2.mem_iff] at hev; rcases hev with rfl | rfl; rfl; exact absurd hv hw2
            exact ⟨none, by simp [sideTwoCut, Sym2.mem_iff, Subtype.ext_iff, hvu], hc1_f2.symm⟩
        · have hT' : ∀ w ∈ S1.ends e, w ∈ T := by
            intro w hw'
            have hnotc : e ∉ cutEdges S1 T := by rw [hcut_eq]; simp [he12]
            obtain ⟨a', b', _, hab'⟩ := ends_eq_pair S1 e
            have hsame := endpoints_same_side S1 T hnotc hab'
            rw [hab', Sym2.mem_iff] at hev hw'; rcases hev with rfl | rfl <;> rcases hw' with rfl | rfl; exact hv; exact hsame.mp hv; exact hsame.mpr hv; exact hv
          exact ⟨some ⟨e, hT'⟩, (mem_liftSym2 hT' ⟨v, hv⟩).mpr hev, by dsimp only [c1]; rw [if_neg he12, dif_pos hT']⟩
      · rintro ⟨e, hev, rfl⟩
        cases e with
        | none =>
          have hvu : v = u1 ∨ v = u2 := by
            have := hev; simp only [sideTwoCut, Sym2.mem_iff, Subtype.ext_iff] at this; exact this.imp Subtype.ext Subtype.ext
          rcases hvu with rfl | rfl
          · exact ⟨f1, by rw [hf1]; simp, hc1_f1⟩
          · exact ⟨f2, by rw [hf2]; simp, hc1_f2⟩
        | some e' =>
          exact ⟨e'.1, (mem_liftSym2 e'.2 ⟨v, hv⟩).mp hev,
            by dsimp only [c1]; rw [if_neg (hnot_int_T e'.1 e'.2), dif_pos e'.2]⟩
    · have hvTc : v ∈ Tᶜ := mem_compl.mpr hv
      rw [hTc_eq, mem_insert, mem_singleton] at hvTc
      refine ⟨w_star, ?_⟩
      rcases hvTc with rfl | rfl
      · have hinc' : incEdges S1 v = {f1, e_in, e_par} := by rw [hinc_w1, ← hpair]
        rw [hinc', image_insert, image_insert, image_singleton, hc1_f1, hc1_ein, hc1_epar, hstar]
      · have hinc' : incEdges S1 v = {f2, e_in, e_par} := by rw [hinc_w2, ← hpair]
        rw [hinc', image_insert, image_insert, image_singleton, hc1_f2, hc1_ein, hc1_epar, hstar]
  rcases hex_inl with h1 | h2
  · exact hfinish g1 g2 rfl hg12 h1
  · exact hfinish g2 g1 (Finset.pair_comm g2 g1) hg12.symm h2

set_option maxHeartbeats 800000 in
/-- Case 4 of 4-cycle lifting on 16 vertices: `S1 = smoothFourCycle M fc` is simple and has a 3-cut `(9, 3)` with Petersen side. -/
lemma lift_four_cycle_three_cut_12 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (hcub : IsCubic M)
    (hsimp : ∀ e1 e2 : E, M.ends e1 = M.ends e2 → e1 = e2)
    (htf : ∀ x y z : V, ∀ e1 e2 e3 : E, M.ends e1 = s(x, y) → M.ends e2 = s(y, z) → M.ends e3 = s(z, x) → False)
    (fc : FourCycleData M)
    (hcub1 : IsCubic (smoothFourCycle M fc))
    (hsimp1 : ∀ e1 e2, (smoothFourCycle M fc).ends e1 = (smoothFourCycle M fc).ends e2 → e1 = e2)
    (hcard1 : Fintype.card {v : V // v ∉ fc.verts} = 12)
    (T : Finset {v : V // v ∉ fc.verts}) (hT9 : T.card = 9) (hTc3 : Tᶜ.card = 3)
    (hcut3 : (cutEdges (smoothFourCycle M fc) T).card = 3)
    (hpet : IsPetersenIso (contractSide (smoothFourCycle M fc) T)) :
    HasPetCol M := by
  let S1 := smoothFourCycle M fc
  obtain ⟨w1, w2, w3, hw12, hw13, hw23, hTc_eq⟩ := Finset.card_eq_three.mp hTc3
  have hw1Tc : w1 ∈ Tᶜ := by rw [hTc_eq]; simp
  have hw2Tc : w2 ∈ Tᶜ := by rw [hTc_eq]; simp
  have hw3Tc : w3 ∈ Tᶜ := by rw [hTc_eq]; simp
  -- Each w ∈ Tᶜ has at least 1 incident cut edge (since S1 is simple and |Tᶜ \ {w}| = 2)
  have hcut_pos : ∀ w ∈ Tᶜ, ∃ f ∈ cutEdges S1 T, w ∈ S1.ends f := by
    intro w hwTc
    by_contra hnone
    push Not at hnone
    -- All 3 incident edges at w stay in Tᶜ; each goes to a distinct vertex of Tᶜ.erase w (card 2), contradiction!
    have hother : ∀ e ∈ incEdges S1 w, ∃ y ∈ Tᶜ.erase w, S1.ends e = s(w, y) := by
      intro e he
      have hw : w ∈ S1.ends e := (mem_filter.mp he).2
      obtain ⟨y, hyw, hey⟩ := ends_eq_of_mem S1 hw
      have hyTc : y ∈ Tᶜ := by
        rw [mem_compl]; intro hyT
        exact hnone e ((mem_cutEdges_iff S1 T e).mpr ⟨y, hyT, w, mem_compl.mp hwTc, by rw [hey, Sym2.eq_swap]⟩) hw
      exact ⟨y, mem_erase.mpr ⟨hyw, hyTc⟩, hey⟩
    let φ : {e // e ∈ incEdges S1 w} → {y // y ∈ Tᶜ.erase w} := fun e =>
      ⟨(hother e.1 e.2).choose, (hother e.1 e.2).choose_spec.1⟩
    have hφinj : Function.Injective φ := by
      intro a b hab
      have h1 := (hother a.1 a.2).choose_spec.2
      have h2 := (hother b.1 b.2).choose_spec.2
      have heq : (hother a.1 a.2).choose = (hother b.1 b.2).choose := congrArg Subtype.val hab
      exact Subtype.ext (hsimp1 a.1 b.1 (by rw [h1, h2, heq]))
    have hle := Fintype.card_le_of_injective φ hφinj
    simp only [Fintype.card_coe] at hle
    have hdeg : (incEdges S1 w).card = 3 := hcub1 w
    have her : (Tᶜ.erase w).card = 2 := by rw [card_erase_of_mem hwTc, hTc3]
    omega
  obtain ⟨f1, hf1c, hw1f1⟩ := hcut_pos w1 hw1Tc
  obtain ⟨f2, hf2c, hw2f2⟩ := hcut_pos w2 hw2Tc
  obtain ⟨f3, hf3c, hw3f3⟩ := hcut_pos w3 hw3Tc
  -- Each cut edge has a unique endpoint in Tᶜ, so f1, f2, f3 are distinct!
  have hcut_uniq : ∀ {f} {a b}, f ∈ cutEdges S1 T → a ∈ Tᶜ → b ∈ Tᶜ → a ∈ S1.ends f → b ∈ S1.ends f → a = b := by
    intro f a b hfc haTc hbTc haf hbf
    obtain ⟨u, huT, v, hvT, hfuv⟩ := (mem_cutEdges_iff S1 T f).mp hfc
    rw [hfuv, Sym2.mem_iff] at haf hbf
    have hav : a = v := by rcases haf with rfl | rfl; exact absurd huT (mem_compl.mp haTc); rfl
    have hbv : b = v := by rcases hbf with rfl | rfl; exact absurd huT (mem_compl.mp hbTc); rfl
    exact hav.trans hbv.symm
  have hf12 : f1 ≠ f2 := fun h => hw12 (hcut_uniq hf1c hw1Tc hw2Tc hw1f1 (h ▸ hw2f2))
  have hf13 : f1 ≠ f3 := fun h => hw13 (hcut_uniq hf1c hw1Tc hw3Tc hw1f1 (h ▸ hw3f3))
  have hf23 : f2 ≠ f3 := fun h => hw23 (hcut_uniq hf2c hw2Tc hw3Tc hw2f2 (h ▸ hw3f3))
  have hcut_eq : cutEdges S1 T = {f1, f2, f3} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [card_insert_of_notMem (by simp [hf12, hf13]), card_pair hf23, hcut3]
  -- Extract the 3 triangle edges t12, t23, t31
  have htri_edges : ∀ a b c, ({a, b, c} : Finset _) = Tᶜ → a ≠ b → a ≠ c → b ≠ c →
      ∀ fa ∈ cutEdges S1 T, a ∈ S1.ends fa →
      ∃ e1 e2, e1 ≠ e2 ∧ e1 ≠ fa ∧ e2 ≠ fa ∧ S1.ends e1 = s(a, b) ∧ S1.ends e2 = s(a, c) ∧
        incEdges S1 a = {fa, e1, e2} := by
    intro a b c habc hab hac hbc fa hfac hafa
    have haTc : a ∈ Tᶜ := by rw [← habc]; simp
    have hfa_inc : fa ∈ incEdges S1 a := mem_filter.mpr ⟨mem_univ _, hafa⟩
    have her2 : ((incEdges S1 a).erase fa).card = 2 := by
      rw [card_erase_of_mem hfa_inc]; have hdeg : (incEdges S1 a).card = 3 := hcub1 a; omega
    obtain ⟨g1, g2, hg12, hg_eq⟩ := Finset.card_eq_two.mp her2
    have hother : ∀ g ∈ ({g1, g2} : Finset _), g ≠ fa ∧ (S1.ends g = s(a, b) ∨ S1.ends g = s(a, c)) := by
      intro g hg
      have hgm : g ∈ (incEdges S1 a).erase fa := by rw [hg_eq]; exact hg
      have hgfa : g ≠ fa := (mem_erase.mp hgm).1
      have hga : a ∈ S1.ends g := (mem_filter.mp (mem_erase.mp hgm).2).2
      have hnotc : g ∉ cutEdges S1 T := by
        intro hgc
        have hga_eq : g = fa := by
          -- both g and fa are cut edges incident to a ∈ Tᶜ, so must be the same cut edge!
          have hdisj_f : ∀ x ∈ ({f1, f2, f3} : Finset _), a ∈ S1.ends x → x = fa := by
            intro x hx hxa
            have hfa_mem : fa ∈ ({f1, f2, f3} : Finset _) := by rw [← hcut_eq]; exact hfac
            simp only [mem_insert, mem_singleton] at hx hfa_mem
            rcases hx with rfl | rfl | rfl <;> rcases hfa_mem with rfl | rfl | rfl
            · rfl
            · exact absurd (hcut_uniq hf1c haTc hw1Tc hxa hw1f1 ▸ hcut_uniq hf2c haTc hw2Tc hafa hw2f2) hw12
            · exact absurd (hcut_uniq hf1c haTc hw1Tc hxa hw1f1 ▸ hcut_uniq hf3c haTc hw3Tc hafa hw3f3) hw13
            · exact absurd (hcut_uniq hf2c haTc hw2Tc hxa hw2f2 ▸ hcut_uniq hf1c haTc hw1Tc hafa hw1f1) hw12.symm
            · rfl
            · exact absurd (hcut_uniq hf2c haTc hw2Tc hxa hw2f2 ▸ hcut_uniq hf3c haTc hw3Tc hafa hw3f3) hw23
            · exact absurd (hcut_uniq hf3c haTc hw3Tc hxa hw3f3 ▸ hcut_uniq hf1c haTc hw1Tc hafa hw1f1) hw13.symm
            · exact absurd (hcut_uniq hf3c haTc hw3Tc hxa hw3f3 ▸ hcut_uniq hf2c haTc hw2Tc hafa hw2f2) hw23.symm
            · rfl
          exact hdisj_f g (by rw [← hcut_eq]; exact hgc) hga
        exact hgfa hga_eq
      obtain ⟨y, hya, hgy⟩ := ends_eq_of_mem S1 hga
      have hyTc : y ∈ Tᶜ := by
        rw [mem_compl]; intro hyT
        exact hnotc ((mem_cutEdges_iff S1 T g).mpr ⟨y, hyT, a, mem_compl.mp haTc, by rw [hgy, Sym2.eq_swap]⟩)
      rw [← habc, mem_insert, mem_insert, mem_singleton] at hyTc
      rcases hyTc with rfl | rfl | rfl
      · exact absurd rfl hya
      · exact ⟨hgfa, Or.inl hgy⟩
      · exact ⟨hgfa, Or.inr hgy⟩
    obtain ⟨hg1fa, hg1e⟩ := hother g1 (by simp)
    obtain ⟨hg2fa, hg2e⟩ := hother g2 (by simp)
    have hinc_a : incEdges S1 a = {fa, g1, g2} := by rw [← Finset.insert_erase hfa_inc, hg_eq]
    rcases hg1e with h1b | h1c <;> rcases hg2e with h2b | h2c
    · exact absurd (hsimp1 g1 g2 (h1b.trans h2b.symm)) hg12
    · exact ⟨g1, g2, hg12, hg1fa, hg2fa, h1b, h2c, hinc_a⟩
    · exact ⟨g2, g1, hg12.symm, hg2fa, hg1fa, h2b, h1c, by rw [hinc_a, Finset.pair_comm g1 g2]⟩
    · exact absurd (hsimp1 g1 g2 (h1c.trans h2c.symm)) hg12
  obtain ⟨t12, t31, ht12_31, ht12_f1, ht31_f1, ht12_ends, ht31_ends, hinc_w1⟩ :=
    htri_edges w1 w2 w3 hTc_eq.symm hw12 hw13 hw23 f1 hf1c hw1f1
  obtain ⟨t23, t12', ht23_12', ht23_f2, _, ht23_ends, ht12'_ends, hinc_w2⟩ :=
    htri_edges w2 w3 w1 (by rw [hTc_eq, Finset.insert_comm w1 w2, Finset.pair_comm w1 w3]) hw23 hw12.symm hw13.symm f2 hf2c hw2f2
  have ht12'_eq : t12' = t12 := hsimp1 t12' t12 (by rw [ht12'_ends, ht12_ends, Sym2.eq_swap])
  subst t12'
  have ht31_ends' : S1.ends t31 = s(w3, w1) := by rw [ht31_ends, Sym2.eq_swap]
  have ht23_ends' : S1.ends t23 = s(w3, w2) := by rw [ht23_ends, Sym2.eq_swap]
  have ht23_31 : t23 ≠ t31 := fun h => by
    rw [h, ht31_ends', Sym2.eq_iff] at ht23_ends'
    rcases ht23_ends' with ⟨_, h'⟩ | ⟨h', _⟩
    · exact hw12 h'
    · exact hw23 h'.symm
  have ht31_f3 : t31 ≠ f3 := by
    intro h
    obtain ⟨u, huT, _, _, hf3e⟩ := (mem_cutEdges_iff S1 T f3).mp hf3c
    have : u ∈ s(w1, w3) := by rw [← ht31_ends, h, hf3e]; simp
    rw [Sym2.mem_iff] at this; rcases this with rfl | rfl
    · exact (mem_compl.mp hw1Tc) huT
    · exact (mem_compl.mp hw3Tc) huT
  have ht23_f3 : t23 ≠ f3 := by
    intro h
    obtain ⟨u, huT, _, _, hf3e⟩ := (mem_cutEdges_iff S1 T f3).mp hf3c
    have : u ∈ s(w2, w3) := by rw [← ht23_ends, h, hf3e]; simp
    rw [Sym2.mem_iff] at this; rcases this with rfl | rfl
    · exact (mem_compl.mp hw2Tc) huT
    · exact (mem_compl.mp hw3Tc) huT
  have hinc_w3 : incEdges S1 w3 = {f3, t23, t31} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro g hg; simp only [mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hw3f3⟩
      · exact mem_filter.mpr ⟨mem_univ _, by rw [ht23_ends]; simp⟩
      · exact mem_filter.mpr ⟨mem_univ _, by rw [ht31_ends]; simp⟩
    · rw [card_insert_of_notMem (by simp [ht23_f3.symm, ht31_f3.symm]), card_pair ht23_31]
      have hdeg : (incEdges S1 w3).card = 3 := hcub1 w3; omega
  -- Helper: given an ordering (a1, a2, a3) of Tᶜ with cut edges (fa1, fa2, fa3) and triangle edges (eab, ebc, eca),
  -- build Petersen coloring c1 of S1; if good pair, lift directly; if bad pair, lift via rotated 4-cycle!
  obtain ⟨ψ, χ, hχ⟩ := hpet
  have hmkT : ∀ e ∈ cutEdges S1 T, ∃ u ∈ T, u ∈ S1.ends e := fun e he => by
    obtain ⟨u, huT, _, _, hend⟩ := (mem_cutEdges_iff S1 T e).mp he
    exact ⟨u, huT, by rw [hend]; simp⟩
  let f1C : {e // ∃ u ∈ T, u ∈ S1.ends e} := ⟨f1, hmkT f1 hf1c⟩
  let f2C : {e // ∃ u ∈ T, u ∈ S1.ends e} := ⟨f2, hmkT f2 hf2c⟩
  let f3C : {e // ∃ u ∈ T, u ∈ S1.ends e} := ⟨f3, hmkT f3 hf3c⟩
  have hnotT_tri : ∀ e, S1.ends e = s(w1, w2) ∨ S1.ends e = s(w2, w3) ∨ S1.ends e = s(w1, w3) →
      ¬ (∃ u ∈ T, u ∈ S1.ends e) := by
    intro e he ⟨u, huT, hue⟩
    rcases he with h | h | h <;> rw [h, Sym2.mem_iff] at hue <;> rcases hue with rfl | rfl
    · exact (mem_compl.mp hw1Tc) huT
    · exact (mem_compl.mp hw2Tc) huT
    · exact (mem_compl.mp hw2Tc) huT
    · exact (mem_compl.mp hw3Tc) huT
    · exact (mem_compl.mp hw1Tc) huT
    · exact (mem_compl.mp hw3Tc) huT
  have hχ_star : ∀ u : Option {v : {v : V // v ∉ fc.verts} // v ∈ T},
      (incEdges (contractSide S1 T) u).image χ = pStar (ψ u) := by
    intro u; ext col
    simp only [mem_image, incEdges, mem_filter, mem_univ, true_and, pStar_iff_ends]
    constructor
    · rintro ⟨e, hu, rfl⟩
      have h1 : ψ u ∈ Sym2.map ψ ((contractSide S1 T).ends e) := Sym2.mem_map.mpr ⟨u, hu, rfl⟩
      rw [hχ e, Sym2.mem_iff] at h1; exact h1.imp Eq.symm Eq.symm
    · intro hcol
      refine ⟨χ.symm col, ?_, χ.apply_symm_apply col⟩
      have h1 : ψ u ∈ Sym2.map ψ ((contractSide S1 T).ends (χ.symm col)) := by
        rw [hχ (χ.symm col), χ.apply_symm_apply, Sym2.mem_iff]; exact hcol.imp Eq.symm Eq.symm
      rw [Sym2.mem_map] at h1; obtain ⟨w, hw, hwu⟩ := h1; exact ψ.injective hwu ▸ hw
  have hinc_none : incEdges (contractSide S1 T) none = {f1C, f2C, f3C} := by
    ext e
    simp only [incEdges, mem_filter, mem_univ, true_and, mem_contractSide_none, hcut_eq,
      mem_insert, mem_singleton, Subtype.ext_iff, f1C, f2C, f3C]
  have hp_none : ({χ f1C, χ f2C, χ f3C} : Finset (Fin 15)) = pStar (ψ none) := by
    have := hχ_star none
    rw [hinc_none, image_insert, image_insert, image_singleton] at this; exact this
  -- Build c1 on S1
  let c1 : (Fin 2 ⊕ {e : E // ∀ w ∈ M.ends e, w ∉ fc.verts}) → Fin 15 := fun e =>
    if h : ∃ u ∈ T, u ∈ S1.ends e then χ ⟨e, h⟩
    else if e = t12 then χ f3C
    else if e = t23 then χ f1C
    else χ f2C
  have hc1_valid : ∀ u : {v : V // v ∉ fc.verts}, ∃ w : Fin 10, (incEdges S1 u).image c1 = pStar w := by
    intro u
    by_cases hu : u ∈ T
    · refine ⟨ψ (some ⟨u, hu⟩), ?_⟩
      rw [← hχ_star (some ⟨u, hu⟩)]; ext col
      simp only [mem_image, incEdges, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨e, heu, rfl⟩
        have hT : ∃ x ∈ T, x ∈ S1.ends e := ⟨u, hu, heu⟩
        exact ⟨⟨e, hT⟩, (mem_contractSide_some S1 T ⟨e, hT⟩ ⟨u, hu⟩).mpr heu, by dsimp only [c1]; rw [dif_pos hT]⟩
      · rintro ⟨e, heu, rfl⟩
        exact ⟨e.1, (mem_contractSide_some S1 T e ⟨u, hu⟩).mp heu, by dsimp only [c1]; rw [dif_pos e.2]⟩
    · have huTc : u ∈ Tᶜ := mem_compl.mpr hu
      simp only [hTc_eq, mem_insert, mem_singleton] at huTc
      refine ⟨ψ none, ?_⟩
      rw [← hp_none]
      have hc_f1 : c1 f1 = χ f1C := by dsimp only [c1]; rw [dif_pos (hmkT f1 hf1c)]
      have hc_f2 : c1 f2 = χ f2C := by dsimp only [c1]; rw [dif_pos (hmkT f2 hf2c)]
      have hc_f3 : c1 f3 = χ f3C := by dsimp only [c1]; rw [dif_pos (hmkT f3 hf3c)]
      have hc_t12 : c1 t12 = χ f3C := by
        dsimp only [c1]; rw [dif_neg (hnotT_tri t12 (Or.inl ht12_ends)), if_pos rfl]
      have hc_t23 : c1 t23 = χ f1C := by
        dsimp only [c1]; rw [dif_neg (hnotT_tri t23 (Or.inr (Or.inl ht23_ends))), if_neg ht23_12', if_pos rfl]
      have hc_t31 : c1 t31 = χ f2C := by
        dsimp only [c1]; rw [dif_neg (hnotT_tri t31 (Or.inr (Or.inr ht31_ends))), if_neg ht12_31.symm, if_neg ht23_31.symm]
      rcases huTc with rfl | rfl | rfl
      · rw [hinc_w1, image_insert, image_insert, image_singleton, hc_f1, hc_t12, hc_t31, Finset.pair_comm (χ f3C) (χ f2C)]
      · rw [hinc_w2, image_insert, image_insert, image_singleton, hc_f2, hc_t23, hc_t12, Finset.insert_comm (χ f2C) (χ f1C)]
      · rw [hinc_w3, image_insert, image_insert, image_singleton, hc_f3, hc_t23, hc_t31,
            Finset.insert_comm (χ f3C) (χ f1C), Finset.pair_comm (χ f3C) (χ f2C)]
  by_cases hgood : pBadPair (c1 (Sum.inl 0)) (c1 (Sum.inl 1)) = false
  · exact lift_four_cycle_good_PetCol M hcub hsimp fc c1 hc1_valid hgood
  have hbad : pBadPair (c1 (Sum.inl 0)) (c1 (Sum.inl 1)) = true := Bool.eq_true_of_not_eq_false hgood
  -- Since M is triangle-free, at least one of t12, t23, t31 is in {Sum.inl 0, Sum.inl 1}
  have hex_tri : (t12 = Sum.inl 0 ∨ t12 = Sum.inl 1) ∨ (t23 = Sum.inl 0 ∨ t23 = Sum.inl 1) ∨ (t31 = Sum.inl 0 ∨ t31 = Sum.inl 1) := by
    by_contra hnot
    push Not at hnot
    cases ht12 : t12 with
    | inl i => fin_cases i; exact hnot.1.1 ht12; exact hnot.1.2 ht12
    | inr e12' =>
      cases ht23 : t23 with
      | inl i => fin_cases i; exact hnot.2.1.1 ht23; exact hnot.2.1.2 ht23
      | inr e23' =>
        cases ht31 : t31 with
        | inl i => fin_cases i; exact hnot.2.2.1 ht31; exact hnot.2.2.2 ht31
        | inr e31' =>
          have hm12 : M.ends e12'.1 = s(w1.1, w2.1) := by
            have := congrArg (Sym2.map Subtype.val) (ht12 ▸ ht12_ends)
            simpa [S1, smoothFourCycle, map_val_liftSym2, Sym2.map_mk] using this
          have hm23 : M.ends e23'.1 = s(w2.1, w3.1) := by
            have := congrArg (Sym2.map Subtype.val) (ht23 ▸ ht23_ends)
            simpa [S1, smoothFourCycle, map_val_liftSym2, Sym2.map_mk] using this
          have hm31 : M.ends e31'.1 = s(w3.1, w1.1) := by
            have := congrArg (Sym2.map Subtype.val) (ht31 ▸ ht31_ends')
            simpa [S1, smoothFourCycle, map_val_liftSym2, Sym2.map_mk] using this
          exact htf w1.1 w2.1 w3.1 e12'.1 e23'.1 e31'.1 hm12 hm23 hm31
  -- Unified bad-pair lifter: given (a1, a2, a3) = Tᶜ with cut edges (fa1, fa2, fa3),
  -- triangle edges (eab, ebc, eca) such that eab ∈ {Sum.inl 0, Sum.inl 1},
  -- and endpoints oriented so that in S2 = smoothFourCycle M fc.rotate,
  -- Sum.inl 0 connects a1 to z_u and Sum.inl 1 connects a2 to z_v where s(z_u, z_v) = S1.ends e_other!
  have hlift_oriented : ∀ (a1 a2 a3 : {v : V // v ∉ fc.verts})
      (ha12 : a1 ≠ a2) (ha13 : a1 ≠ a3) (ha23 : a2 ≠ a3)
      (hTc_a : Tᶜ = {a1, a2, a3})
      (fa1 fa2 fa3 : (Fin 2 ⊕ {e : E // ∀ w ∈ M.ends e, w ∉ fc.verts}))
      (hfa1c : fa1 ∈ cutEdges S1 T) (hfa2c : fa2 ∈ cutEdges S1 T) (hfa3c : fa3 ∈ cutEdges S1 T)
      (hfa1_a : a1 ∈ S1.ends fa1) (hfa2_a : a2 ∈ S1.ends fa2) (hfa3_a : a3 ∈ S1.ends fa3)
      (hfa12 : fa1 ≠ fa2) (hfa13 : fa1 ≠ fa3) (hfa23 : fa2 ≠ fa3)
      (eab ebc eca : (Fin 2 ⊕ {e : E // ∀ w ∈ M.ends e, w ∉ fc.verts}))
      (heab_ends : S1.ends eab = s(a1, a2)) (hebc_ends : S1.ends ebc = s(a2, a3)) (heca_ends : S1.ends eca = s(a3, a1))
      (heab_01 : eab = Sum.inl 0 ∨ eab = Sum.inl 1)
      (z_u z_v : {v : V // v ∉ fc.verts})
      (hrot0 : s(⟨fc.b', fc.hb'_out⟩, ⟨fc.a', fc.ha'_out⟩) = s(a1, z_u))
      (hrot1 : s(⟨fc.c', fc.hc'_out⟩, ⟨fc.d', fc.hd'_out⟩) = s(a2, z_v))
      (hoth_ends : S1.ends (if eab = Sum.inl 0 then Sum.inl 1 else Sum.inl 0) = s(z_u, z_v)),
      HasPetCol M := by
    intro a1 a2 a3 ha12 ha13 ha23 hTc_a fa1 fa2 fa3 hfa1c hfa2c hfa3c hfa1_a hfa2_a hfa3_a
      hfa12 hfa13 hfa23 eab ebc eca heab_ends hebc_ends heca_ends heab_01 z_u z_v hrot0 hrot1 hoth_ends
    let e_other : (Fin 2 ⊕ {e : E // ∀ w ∈ M.ends e, w ∉ fc.verts}) := if eab = Sum.inl 0 then Sum.inl 1 else Sum.inl 0
    let hfa1C : {e // ∃ u ∈ T, u ∈ S1.ends e} := ⟨fa1, hmkT fa1 hfa1c⟩
    let hfa2C : {e // ∃ u ∈ T, u ∈ S1.ends e} := ⟨fa2, hmkT fa2 hfa2c⟩
    let hfa3C : {e // ∃ u ∈ T, u ∈ S1.ends e} := ⟨fa3, hmkT fa3 hfa3c⟩
    have hmem_fa : χ hfa1C ∈ pStar (ψ none) ∧ χ hfa2C ∈ pStar (ψ none) ∧ χ hfa3C ∈ pStar (ψ none) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← hχ_star none]; exact mem_image.mpr ⟨hfa1C, mem_filter.mpr ⟨mem_univ _, (mem_contractSide_none S1 T hfa1C).mpr hfa1c⟩, rfl⟩
      · rw [← hχ_star none]; exact mem_image.mpr ⟨hfa2C, mem_filter.mpr ⟨mem_univ _, (mem_contractSide_none S1 T hfa2C).mpr hfa2c⟩, rfl⟩
      · rw [← hχ_star none]; exact mem_image.mpr ⟨hfa3C, mem_filter.mpr ⟨mem_univ _, (mem_contractSide_none S1 T hfa3C).mpr hfa3c⟩, rfl⟩
    have hne_χ12 : χ hfa1C ≠ χ hfa2C := fun h => hfa12 (congrArg Subtype.val (χ.injective h))
    have hne_χ13 : χ hfa1C ≠ χ hfa3C := fun h => hfa13 (congrArg Subtype.val (χ.injective h))
    have hne_χ23 : χ hfa2C ≠ χ hfa3C := fun h => hfa23 (congrArg Subtype.val (χ.injective h))
    -- Note c1 eab = χ hfa3C!
    have hc1_eab : c1 eab = χ hfa3C := by
      have ha1Tc : a1 ∈ Tᶜ := by rw [hTc_a]; simp
      have ha2Tc : a2 ∈ Tᶜ := by rw [hTc_a]; simp
      have ha3Tc : a3 ∈ Tᶜ := by rw [hTc_a]; simp
      have ha3_cases : a3 = w1 ∨ a3 = w2 ∨ a3 = w3 := by
        have h := ha3Tc; simp only [hTc_eq, mem_insert, mem_singleton] at h; exact h
      rcases ha3_cases with rfl | rfl | rfl
      · have hfa3_eq : fa3 = f1 := by
          have h : fa3 ∈ ({f1, f2, f3} : Finset _) := by rw [← hcut_eq]; exact hfa3c
          simp only [mem_insert, mem_singleton] at h
          rcases h with rfl | rfl | rfl
          · rfl
          · exact absurd (hcut_uniq hf2c hw1Tc hw2Tc hfa3_a hw2f2) hw12
          · exact absurd (hcut_uniq hf3c hw1Tc hw3Tc hfa3_a hw3f3) hw13
        have ha1m : a1 = w2 ∨ a1 = w3 := by
          have h := ha1Tc; simp only [hTc_eq, mem_insert, mem_singleton] at h
          rcases h with h | h | h; exact absurd h ha13; exact Or.inl h; exact Or.inr h
        have ha2m : a2 = w2 ∨ a2 = w3 := by
          have h := ha2Tc; simp only [hTc_eq, mem_insert, mem_singleton] at h
          rcases h with h | h | h; exact absurd h ha23; exact Or.inl h; exact Or.inr h
        have heab_eq : eab = t23 := by
          rcases ha1m with rfl | rfl <;> rcases ha2m with rfl | rfl
          · exact absurd rfl ha12
          · exact hsimp1 eab t23 (heab_ends.trans ht23_ends.symm)
          · exact hsimp1 eab t23 (heab_ends.trans (by rw [ht23_ends, Sym2.eq_swap]))
          · exact absurd rfl ha12
        have hc1_t23 : c1 t23 = χ f1C := by
          dsimp only [c1]; rw [dif_neg (hnotT_tri t23 (Or.inr (Or.inl ht23_ends))), if_neg ht23_12', if_pos rfl]
        rw [heab_eq, hc1_t23]; congr 1; exact Subtype.ext hfa3_eq.symm
      · have hfa3_eq : fa3 = f2 := by
          have h : fa3 ∈ ({f1, f2, f3} : Finset _) := by rw [← hcut_eq]; exact hfa3c
          simp only [mem_insert, mem_singleton] at h
          rcases h with rfl | rfl | rfl
          · exact absurd (hcut_uniq hf1c hw2Tc hw1Tc hfa3_a hw1f1) hw12.symm
          · rfl
          · exact absurd (hcut_uniq hf3c hw2Tc hw3Tc hfa3_a hw3f3) hw23
        have ha1m : a1 = w1 ∨ a1 = w3 := by
          have h := ha1Tc; simp only [hTc_eq, mem_insert, mem_singleton] at h
          rcases h with h | h | h; exact Or.inl h; exact absurd h ha13; exact Or.inr h
        have ha2m : a2 = w1 ∨ a2 = w3 := by
          have h := ha2Tc; simp only [hTc_eq, mem_insert, mem_singleton] at h
          rcases h with h | h | h; exact Or.inl h; exact absurd h ha23; exact Or.inr h
        have heab_eq : eab = t31 := by
          rcases ha1m with rfl | rfl <;> rcases ha2m with rfl | rfl
          · exact absurd rfl ha12
          · exact hsimp1 eab t31 (heab_ends.trans ht31_ends.symm)
          · exact hsimp1 eab t31 (heab_ends.trans (by rw [ht31_ends, Sym2.eq_swap]))
          · exact absurd rfl ha12
        have hc1_t31 : c1 t31 = χ f2C := by
          dsimp only [c1]; rw [dif_neg (hnotT_tri t31 (Or.inr (Or.inr ht31_ends))), if_neg ht12_31.symm, if_neg ht23_31.symm]
        rw [heab_eq, hc1_t31]; congr 1; exact Subtype.ext hfa3_eq.symm
      · have hfa3_eq : fa3 = f3 := by
          have h : fa3 ∈ ({f1, f2, f3} : Finset _) := by rw [← hcut_eq]; exact hfa3c
          simp only [mem_insert, mem_singleton] at h
          rcases h with rfl | rfl | rfl
          · exact absurd (hcut_uniq hf1c hw3Tc hw1Tc hfa3_a hw1f1) hw13.symm
          · exact absurd (hcut_uniq hf2c hw3Tc hw2Tc hfa3_a hw2f2) hw23.symm
          · rfl
        have ha1m : a1 = w1 ∨ a1 = w2 := by
          have h := ha1Tc; simp only [hTc_eq, mem_insert, mem_singleton] at h
          rcases h with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h ha13
        have ha2m : a2 = w1 ∨ a2 = w2 := by
          have h := ha2Tc; simp only [hTc_eq, mem_insert, mem_singleton] at h
          rcases h with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h ha23
        have heab_eq : eab = t12 := by
          rcases ha1m with rfl | rfl <;> rcases ha2m with rfl | rfl
          · exact absurd rfl ha12
          · exact hsimp1 eab t12 (heab_ends.trans ht12_ends.symm)
          · exact hsimp1 eab t12 (heab_ends.trans (by rw [ht12_ends, Sym2.eq_swap]))
          · exact absurd rfl ha12
        have hc1_t12 : c1 t12 = χ f3C := by
          dsimp only [c1]; rw [dif_neg (hnotT_tri t12 (Or.inl ht12_ends)), if_pos rfl]
        rw [heab_eq, hc1_t12]; congr 1; exact Subtype.ext hfa3_eq.symm
    -- Show e_other has BOTH endpoints in T (i.e. z_u ∈ T ∧ z_v ∈ T)!
    have hbad_pair : pBadPair (χ hfa3C) (c1 e_other) = true := by
      rw [← hc1_eab]
      rcases heab_01 with h0 | h1
      · have hoth : e_other = Sum.inl 1 := by dsimp only [e_other]; rw [if_pos h0]
        rw [h0, hoth]; exact hbad
      · have hoth : e_other = Sum.inl 0 := by dsimp only [e_other]; rw [if_neg (by rw [h1]; intro hc; cases hc)]
        rw [h1, hoth, pBadPair_symm]; exact hbad
    have hoth_T : ∃ u ∈ T, u ∈ S1.ends e_other := by
      by_contra hno
      have hc1_oth_mem : c1 e_other ∈ pStar (ψ none) := by
        rw [← hp_none]; dsimp only [c1]; rw [dif_neg hno]
        split_ifs <;> simp
      have hg := pGood_of_same_star (ψ none) (χ hfa3C) (c1 e_other) hmem_fa.2.2 hc1_oth_mem
      rw [hbad_pair] at hg; cases hg
    let e_otherC : {e // ∃ u ∈ T, u ∈ S1.ends e} := ⟨e_other, hoth_T⟩
    have hc1_oth : c1 e_other = χ e_otherC := by dsimp only [c1]; rw [dif_pos hoth_T]
    have hoth_not_cut : e_other ∉ cutEdges S1 T := by
      intro hc
      have hmem : χ e_otherC ∈ pStar (ψ none) := by
        rw [← hχ_star none]
        exact mem_image.mpr ⟨e_otherC, mem_filter.mpr ⟨mem_univ _, (mem_contractSide_none S1 T e_otherC).mpr hc⟩, rfl⟩
      have hg := pGood_of_same_star (ψ none) (χ hfa3C) (χ e_otherC) hmem_fa.2.2 hmem
      rw [← hc1_oth, hbad_pair] at hg; cases hg
    have hzuT : z_u ∈ T := by
      obtain ⟨u, huT, hue⟩ := hoth_T
      have hsame := endpoints_same_side S1 T hoth_not_cut hoth_ends
      rw [hoth_ends, Sym2.mem_iff] at hue; rcases hue with rfl | rfl; exact huT; exact hsame.mpr huT
    have hzvT : z_v ∈ T := by
      have hsame := endpoints_same_side S1 T hoth_not_cut hoth_ends
      exact hsame.mp hzuT
    -- Apply pAut_ordered_star_to_zero mapping (ψ none, χ hfa3C, χ hfa1C, χ hfa2C) ↦ (0, 0, 4, 5)!
    obtain ⟨fv, fe, hfvn, hfa3_0, hfa1_4, hfa2_5, hfends, hfbad⟩ :=
      pAut_ordered_star_to_zero (ψ none) (χ hfa3C) (χ hfa1C) (χ hfa2C)
        hmem_fa.2.2 hmem_fa.1 hmem_fa.2.1 hne_χ13.symm hne_χ23.symm hne_χ12
    let x : Fin 15 := fe (χ e_otherC)
    have hbad0 : pBadPair 0 x = true := by
      rw [← hfa3_0, hfbad, ← hc1_oth]; exact hbad_pair
    -- Build vertex bijection ψ2 : {v : V // v ∉ fc.rotate.verts} ≃ Fin 12
    have hverts_eq : fc.rotate.verts = fc.verts := by
      unfold FourCycleData.rotate FourCycleData.verts; dsimp only
      symm
      rw [Finset.insert_comm fc.a fc.b, Finset.insert_comm fc.a fc.c, Finset.pair_comm fc.a fc.d]
    let eV : {v : V // v ∉ fc.rotate.verts} ≃ {v : V // v ∉ fc.verts} :=
      ⟨fun v => ⟨v.1, hverts_eq ▸ v.2⟩, fun v => ⟨v.1, hverts_eq.symm ▸ v.2⟩, fun _ => rfl, fun _ => rfl⟩
    let ψT : {v : V // v ∉ fc.verts} → Fin 12 := fun v =>
      if h : v ∈ T then ⟨(fv (ψ (some ⟨v, h⟩))).1, by omega⟩
      else if v = a1 then 10
      else if v = a2 then 11
      else 0
    have hfv_some_ne0 : ∀ (v : {v : V // v ∉ fc.verts}) (hv : v ∈ T), (fv (ψ (some ⟨v, hv⟩))).1 ≠ 0 := by
      intro v hv h0
      have heq : fv (ψ (some ⟨v, hv⟩)) = fv (ψ none) := by rw [hfvn]; exact Fin.ext h0
      have := ψ.injective (fv.injective heq); cases this
    have hψT_inj : Function.Injective ψT := by
      intro u v huv
      dsimp only [ψT] at huv
      by_cases hu : u ∈ T <;> by_cases hv : v ∈ T
      · rw [dif_pos hu, dif_pos hv] at huv
        have hval : fv (ψ (some ⟨u, hu⟩)) = fv (ψ (some ⟨v, hv⟩)) := Fin.ext (congrArg (Fin.val : Fin 12 → ℕ) huv)
        have hopt := ψ.injective (fv.injective hval)
        exact congrArg Subtype.val (Option.some.inj hopt)
      · rw [dif_pos hu, dif_neg hv] at huv
        have hne0 := hfv_some_ne0 u hu
        have hlt10 : (fv (ψ (some ⟨u, hu⟩))).1 < 10 := (fv (ψ (some ⟨u, hu⟩))).2
        split_ifs at huv <;> (have hval := congrArg (Fin.val : Fin 12 → ℕ) huv; dsimp only at hval; omega)
      · rw [dif_neg hu, dif_pos hv] at huv
        have hne0 := hfv_some_ne0 v hv
        have hlt10 : (fv (ψ (some ⟨v, hv⟩))).1 < 10 := (fv (ψ (some ⟨v, hv⟩))).2
        split_ifs at huv <;> (have hval := congrArg (Fin.val : Fin 12 → ℕ) huv; dsimp only at hval; omega)
      · rw [dif_neg hu, dif_neg hv] at huv
        have huTc : u ∈ Tᶜ := mem_compl.mpr hu
        have hvTc : v ∈ Tᶜ := mem_compl.mpr hv
        simp only [hTc_a, mem_insert, mem_singleton] at huTc hvTc
        rcases huTc with rfl | rfl | rfl <;> rcases hvTc with rfl | rfl | rfl
        all_goals simp only [↓reduceIte, ha12, ha12.symm, ha13, ha13.symm, ha23, ha23.symm] at huv ⊢
        all_goals first | rfl | cases huv
    have hψT_bij : Function.Bijective ψT :=
      (Fintype.bijective_iff_injective_and_card ψT).mpr ⟨hψT_inj, by rw [hcard1, Fintype.card_fin]⟩
    let ψ2 : {v : V // v ∉ fc.rotate.verts} ≃ Fin 12 := eV.trans (Equiv.ofBijective ψT hψT_bij)
    have hψ2_T : ∀ (v : {v : V // v ∉ fc.verts}) (hv : v ∈ T),
        ψ2 (eV.symm v) = ⟨(fv (ψ (some ⟨v, hv⟩))).1, by omega⟩ := by
      intro v hv; change ψT v = _; simp [ψT, hv]
    have hψ2_a1 : ψ2 (eV.symm a1) = 10 := by
      have ha1notT : a1 ∉ T := mem_compl.mp (by rw [hTc_a]; simp)
      change ψT a1 = 10; simp [ψT, ha1notT]
    have hψ2_a2 : ψ2 (eV.symm a2) = 11 := by
      have ha2notT : a2 ∉ T := mem_compl.mp (by rw [hTc_a]; simp)
      change ψT a2 = 11; simp [ψT, ha2notT, ha12.symm]
    have hψ2_a3 : ψ2 (eV.symm a3) = 0 := by
      have ha3notT : a3 ∉ T := mem_compl.mp (by rw [hTc_a]; simp)
      change ψT a3 = 0; simp [ψT, ha3notT, ha13.symm, ha23.symm]
    -- Map u2 = ψT z_u, v2 = ψT z_v
    let u2 : Fin 12 := ψT z_u
    let v2 : Fin 12 := ψT z_v
    have hx_ends : s((pEdgeEnds x).1, (pEdgeEnds x).2) =
        s(fv (ψ (some ⟨z_u, hzuT⟩)), fv (ψ (some ⟨z_v, hzvT⟩))) := by
      rw [hfends (χ e_otherC)]
      have h1 := congrArg (Sym2.map fv) (hχ e_otherC)
      have hce : (contractSide S1 T).ends e_otherC = s(some ⟨z_u, hzuT⟩, some ⟨z_v, hzvT⟩) := by
        dsimp only [contractSide, e_otherC]; rw [hoth_ends, Sym2.map_mk, dif_pos hzuT, dif_pos hzvT]
      rw [hce, Sym2.map_mk, Sym2.map_mk] at h1
      exact h1.symm
    have hx_ne_045 : x ≠ 0 ∧ x ≠ 4 ∧ x ≠ 5 := by
      rcases pBadPair_zero_cases x hbad0 with hx8 | hx12
      · simp [hx8]
      · simp [hx12]
    have hcol_ex : ∃ col : Fin 18 → Fin 3, checkTriSwap3EC x u2 v2 col = true := by
      have hu2v : u2 = ⟨(fv (ψ (some ⟨z_u, hzuT⟩))).1, by omega⟩ := by simp [u2, ψT, hzuT]
      have hv2v : v2 = ⟨(fv (ψ (some ⟨z_v, hzvT⟩))).1, by omega⟩ := by simp [v2, ψT, hzvT]
      rcases pBadPair_zero_cases x hbad0 with hx8 | hx12
      · rw [hx8] at hx_ends ⊢
        change s((3 : Fin 10), (8 : Fin 10)) = s(fv (ψ (some ⟨z_u, hzuT⟩)), fv (ψ (some ⟨z_v, hzvT⟩))) at hx_ends
        rw [Sym2.eq_iff] at hx_ends
        rcases hx_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu3 : u2 = 3 := by rw [hu2v]; exact Fin.ext (congrArg (Fin.val : Fin 10 → ℕ) h1.symm)
          have hv8 : v2 = 8 := by rw [hv2v]; exact Fin.ext (congrArg (Fin.val : Fin 10 → ℕ) h2.symm)
          exact ⟨triSwapCol8A, by rw [hu3, hv8]; exact triSwapCols_valid.1⟩
        · have hu8 : u2 = 8 := by rw [hu2v]; exact Fin.ext (congrArg (Fin.val : Fin 10 → ℕ) h2.symm)
          have hv3 : v2 = 3 := by rw [hv2v]; exact Fin.ext (congrArg (Fin.val : Fin 10 → ℕ) h1.symm)
          exact ⟨triSwapCol8B, by rw [hu8, hv3]; exact triSwapCols_valid.2.1⟩
      · rw [hx12] at hx_ends ⊢
        change s((7 : Fin 10), (9 : Fin 10)) = s(fv (ψ (some ⟨z_u, hzuT⟩)), fv (ψ (some ⟨z_v, hzvT⟩))) at hx_ends
        rw [Sym2.eq_iff] at hx_ends
        rcases hx_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu7 : u2 = 7 := by rw [hu2v]; exact Fin.ext (congrArg (Fin.val : Fin 10 → ℕ) h1.symm)
          have hv9 : v2 = 9 := by rw [hv2v]; exact Fin.ext (congrArg (Fin.val : Fin 10 → ℕ) h2.symm)
          exact ⟨triSwapCol12A, by rw [hu7, hv9]; exact triSwapCols_valid.2.2.1⟩
        · have hu9 : u2 = 9 := by rw [hu2v]; exact Fin.ext (congrArg (Fin.val : Fin 10 → ℕ) h2.symm)
          have hv7 : v2 = 7 := by rw [hv2v]; exact Fin.ext (congrArg (Fin.val : Fin 10 → ℕ) h1.symm)
          exact ⟨triSwapCol12B, by rw [hu9, hv7]; exact triSwapCols_valid.2.2.2⟩
    obtain ⟨col, hcol⟩ := hcol_ex
    -- Helper: convert any S1-edge e ≠ eab, e ≠ e_other into an edge of S2 = smoothFourCycle M fc.rotate
    let S2 := smoothFourCycle M fc.rotate
    have hnot_inl : ∀ e : (Fin 2 ⊕ {e : E // ∀ w ∈ M.ends e, w ∉ fc.verts}),
        e ≠ eab → e ≠ e_other → ∃ e' : {e : E // ∀ w ∈ M.ends e, w ∉ fc.rotate.verts},
          e = Sum.inr ⟨e'.1, fun w hw => hverts_eq ▸ e'.2 w hw⟩ := by
      intro e h1 h2
      cases e with
      | inl i =>
        fin_cases i
        · rcases heab_01 with h0 | h1'
          · exact absurd h0.symm h1
          · exact absurd (by simp [e_other, h1'] : (Sum.inl 0 : Fin 2 ⊕ _) = e_other) h2
        · rcases heab_01 with h0 | h1'
          · exact absurd (by simp [e_other, h0] : (Sum.inl 1 : Fin 2 ⊕ _) = e_other) h2
          · exact absurd h1'.symm h1
      | inr e' =>
        exact ⟨⟨e'.1, fun w hw => hverts_eq.symm ▸ e'.2 w hw⟩, rfl⟩
    -- Notice ebc and eca are both distinct from eab and e_other!
    have hebc_ne_ab : ebc ≠ eab := fun h => by
      rw [h, heab_ends, Sym2.eq_iff] at hebc_ends
      rcases hebc_ends with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ha12 h1
      · exact ha13 h1
    have heca_ne_ab : eca ≠ eab := fun h => by
      rw [h, heab_ends, Sym2.eq_iff] at heca_ends
      rcases heca_ends with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ha13 h1
      · exact ha23 h2
    have hebc_ne_oth : ebc ≠ e_other := fun h => by
      have : z_u ∈ s(a2, a3) := by rw [← hebc_ends, h, hoth_ends]; simp
      rw [Sym2.mem_iff] at this
      have ha2Tc : a2 ∈ Tᶜ := by rw [hTc_a]; simp
      have ha3Tc : a3 ∈ Tᶜ := by rw [hTc_a]; simp
      rcases this with rfl | rfl
      · exact (mem_compl.mp ha2Tc) hzuT
      · exact (mem_compl.mp ha3Tc) hzuT
    have heca_ne_oth : eca ≠ e_other := fun h => by
      have : z_u ∈ s(a3, a1) := by rw [← heca_ends, h, hoth_ends]; simp
      rw [Sym2.mem_iff] at this
      have ha1Tc : a1 ∈ Tᶜ := by rw [hTc_a]; simp
      have ha3Tc : a3 ∈ Tᶜ := by rw [hTc_a]; simp
      rcases this with rfl | rfl
      · exact (mem_compl.mp ha3Tc) hzuT
      · exact (mem_compl.mp ha1Tc) hzuT
    -- For every k < 15, k ≠ x, edge (χ.symm (fe.symm k)).1 is distinct from eab and e_other!
    have hk_not_ab_oth : ∀ (k : Fin 15), k ≠ x →
        (χ.symm (fe.symm k)).1 ≠ eab ∧ (χ.symm (fe.symm k)).1 ≠ e_other := by
      intro k hkx
      constructor
      · intro h
        obtain ⟨u, huT, hue⟩ := (χ.symm (fe.symm k)).2
        rw [h, heab_ends, Sym2.mem_iff] at hue
        have ha1Tc : a1 ∈ Tᶜ := by rw [hTc_a]; simp
        have ha2Tc : a2 ∈ Tᶜ := by rw [hTc_a]; simp
        rcases hue with rfl | rfl; exact (mem_compl.mp ha1Tc) huT; exact (mem_compl.mp ha2Tc) huT
      · intro h
        have hsub : χ.symm (fe.symm k) = e_otherC := Subtype.ext h
        have hk' : fe.symm k = χ e_otherC := by rw [← hsub, χ.apply_symm_apply]
        exact hkx (by rw [← fe.apply_symm_apply k, hk'])
    -- Define the inverse edge map χ2_inv : Fin 18 → E(S2)
    let χ2_inv : Fin 18 → (Fin 2 ⊕ {e : E // ∀ w ∈ M.ends e, w ∉ fc.rotate.verts}) := fun k =>
      if k.1 = 17 then Sum.inl 0
      else if hx : k.1 = x.1 then Sum.inl 1
      else if k.1 = 15 then Sum.inr (hnot_inl eca heca_ne_ab heca_ne_oth).choose
      else if k.1 = 16 then Sum.inr (hnot_inl ebc hebc_ne_ab hebc_ne_oth).choose
      else if h : k.1 < 15 then
        have hkx : (⟨k.1, h⟩ : Fin 15) ≠ x := fun heq => hx (congrArg (Fin.val : Fin 15 → ℕ) heq)
        Sum.inr (hnot_inl _ (hk_not_ab_oth ⟨k.1, h⟩ hkx).1 (hk_not_ab_oth ⟨k.1, h⟩ hkx).2).choose
      else Sum.inl 0
    -- Verify χ2_inv is injective
    have hχ2_inj : Function.Injective χ2_inv := by
      -- Helper to recover S1-edge equality from Sum.inr equality
      have hinr_eq : ∀ {e1 e2 : Fin 2 ⊕ {e : E // ∀ w ∈ M.ends e, w ∉ fc.verts}}
          {e1' e2' : {e : E // ∀ w ∈ M.ends e, w ∉ fc.rotate.verts}},
          e1 = Sum.inr ⟨e1'.1, fun w hw => hverts_eq ▸ e1'.2 w hw⟩ →
          e2 = Sum.inr ⟨e2'.1, fun w hw => hverts_eq ▸ e2'.2 w hw⟩ →
          (Sum.inr e1' : Fin 2 ⊕ _) = Sum.inr e2' → e1 = e2 := by
        intro e1 e2 e1' e2' h1 h2 h
        have he : e1' = e2' := Sum.inr.inj h
        subst he
        exact h1.trans h2.symm
      have heca_ne_ebc : eca ≠ ebc := fun h => by
        have h' : s(a2, a3) = s(a3, a1) := by rw [← hebc_ends, ← h, heca_ends]
        rw [Sym2.eq_iff] at h'
        rcases h' with ⟨p, _⟩ | ⟨p, _⟩
        · exact ha23 p
        · exact ha12 p.symm
      intro k1 k2 hEq
      dsimp only [χ2_inv] at hEq
      have hne_x15 : x.1 ≠ 15 := by omega
      have hne_x16 : x.1 ≠ 16 := by omega
      have hne_x17 : x.1 ≠ 17 := by omega
      split_ifs at hEq with h1_17 h2_17 h2_x h2_15 h2_16 h2_lt h1_x h2_17' h2_x' h2_15' h2_16' h2_lt'
        h1_15 h2_17'' h2_x'' h2_15'' h2_16'' h2_lt'' h1_16 h2_17''' h2_x''' h2_15''' h2_16''' h2_lt'''
        h1_lt h2_17'''' h2_x'''' h2_15'''' h2_16'''' h2_lt''''
      all_goals try first
        | exact Fin.ext (by omega)
        | cases hEq
      -- 7 remaining cases: (15,16), (15,<15), (16,15), (16,<15), (<15,15), (<15,16), (<15,<15)
      · exact absurd (hinr_eq (hnot_inl eca heca_ne_ab heca_ne_oth).choose_spec
          (hnot_inl ebc hebc_ne_ab hebc_ne_oth).choose_spec hEq) heca_ne_ebc
      · have h1 := hinr_eq (hnot_inl eca heca_ne_ab heca_ne_oth).choose_spec
          (hnot_inl _ (hk_not_ab_oth ⟨k2.1, h2_lt''⟩ (fun heq => h2_x'' (congrArg (Fin.val : Fin 15 → ℕ) heq))).1
            (hk_not_ab_oth ⟨k2.1, h2_lt''⟩ (fun heq => h2_x'' (congrArg (Fin.val : Fin 15 → ℕ) heq))).2).choose_spec hEq
        obtain ⟨u, huT, hue⟩ := (χ.symm (fe.symm ⟨k2.1, h2_lt''⟩)).2
        rw [← h1, heca_ends, Sym2.mem_iff] at hue
        have ha1Tc : a1 ∈ Tᶜ := by rw [hTc_a]; simp
        have ha3Tc : a3 ∈ Tᶜ := by rw [hTc_a]; simp
        rcases hue with rfl | rfl; exact False.elim ((mem_compl.mp ha3Tc) huT); exact False.elim ((mem_compl.mp ha1Tc) huT)
      · exact absurd (hinr_eq (hnot_inl ebc hebc_ne_ab hebc_ne_oth).choose_spec
          (hnot_inl eca heca_ne_ab heca_ne_oth).choose_spec hEq) heca_ne_ebc.symm
      · have h1 := hinr_eq (hnot_inl ebc hebc_ne_ab hebc_ne_oth).choose_spec
          (hnot_inl _ (hk_not_ab_oth ⟨k2.1, h2_lt'''⟩ (fun heq => h2_x''' (congrArg (Fin.val : Fin 15 → ℕ) heq))).1
            (hk_not_ab_oth ⟨k2.1, h2_lt'''⟩ (fun heq => h2_x''' (congrArg (Fin.val : Fin 15 → ℕ) heq))).2).choose_spec hEq
        obtain ⟨u, huT, hue⟩ := (χ.symm (fe.symm ⟨k2.1, h2_lt'''⟩)).2
        rw [← h1, hebc_ends, Sym2.mem_iff] at hue
        have ha2Tc : a2 ∈ Tᶜ := by rw [hTc_a]; simp
        have ha3Tc : a3 ∈ Tᶜ := by rw [hTc_a]; simp
        rcases hue with rfl | rfl; exact False.elim ((mem_compl.mp ha2Tc) huT); exact False.elim ((mem_compl.mp ha3Tc) huT)
      · have h1 := hinr_eq
          (hnot_inl _ (hk_not_ab_oth ⟨k1.1, h1_lt⟩ (fun heq => h1_x (congrArg (Fin.val : Fin 15 → ℕ) heq))).1
            (hk_not_ab_oth ⟨k1.1, h1_lt⟩ (fun heq => h1_x (congrArg (Fin.val : Fin 15 → ℕ) heq))).2).choose_spec
          (hnot_inl eca heca_ne_ab heca_ne_oth).choose_spec hEq
        obtain ⟨u, huT, hue⟩ := (χ.symm (fe.symm ⟨k1.1, h1_lt⟩)).2
        rw [h1, heca_ends, Sym2.mem_iff] at hue
        have ha1Tc : a1 ∈ Tᶜ := by rw [hTc_a]; simp
        have ha3Tc : a3 ∈ Tᶜ := by rw [hTc_a]; simp
        rcases hue with rfl | rfl; exact False.elim ((mem_compl.mp ha3Tc) huT); exact False.elim ((mem_compl.mp ha1Tc) huT)
      · have h1 := hinr_eq
          (hnot_inl _ (hk_not_ab_oth ⟨k1.1, h1_lt⟩ (fun heq => h1_x (congrArg (Fin.val : Fin 15 → ℕ) heq))).1
            (hk_not_ab_oth ⟨k1.1, h1_lt⟩ (fun heq => h1_x (congrArg (Fin.val : Fin 15 → ℕ) heq))).2).choose_spec
          (hnot_inl ebc hebc_ne_ab hebc_ne_oth).choose_spec hEq
        obtain ⟨u, huT, hue⟩ := (χ.symm (fe.symm ⟨k1.1, h1_lt⟩)).2
        rw [h1, hebc_ends, Sym2.mem_iff] at hue
        have ha2Tc : a2 ∈ Tᶜ := by rw [hTc_a]; simp
        have ha3Tc : a3 ∈ Tᶜ := by rw [hTc_a]; simp
        rcases hue with rfl | rfl; exact False.elim ((mem_compl.mp ha2Tc) huT); exact False.elim ((mem_compl.mp ha3Tc) huT)
      · have h1 := hinr_eq
          (hnot_inl _ (hk_not_ab_oth ⟨k1.1, h1_lt⟩ (fun heq => h1_x (congrArg (Fin.val : Fin 15 → ℕ) heq))).1
            (hk_not_ab_oth ⟨k1.1, h1_lt⟩ (fun heq => h1_x (congrArg (Fin.val : Fin 15 → ℕ) heq))).2).choose_spec
          (hnot_inl _ (hk_not_ab_oth ⟨k2.1, h2_lt''''⟩ (fun heq => h2_x'''' (congrArg (Fin.val : Fin 15 → ℕ) heq))).1
            (hk_not_ab_oth ⟨k2.1, h2_lt''''⟩ (fun heq => h2_x'''' (congrArg (Fin.val : Fin 15 → ℕ) heq))).2).choose_spec hEq
        have hsub : χ.symm (fe.symm ⟨k1.1, h1_lt⟩) = χ.symm (fe.symm ⟨k2.1, h2_lt''''⟩) := Subtype.ext h1
        have hfin : (⟨k1.1, h1_lt⟩ : Fin 15) = ⟨k2.1, h2_lt''''⟩ := fe.symm.injective (χ.symm.injective hsub)
        exact Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) hfin)
    -- Compute Fintype.card E(S2) = 18 via cubicity of S2 on 12 vertices
    have hcub2 : IsCubic S2 := smoothFourCycle_isCubic M hcub hsimp fc.rotate
    have hcard_E2 : Fintype.card (Fin 2 ⊕ {e : E // ∀ w ∈ M.ends e, w ∉ fc.rotate.verts}) = 18 := by
      have hsum : ∑ v : {v : V // v ∉ fc.rotate.verts}, mdeg S2 v =
          2 * Fintype.card (Fin 2 ⊕ {e : E // ∀ w ∈ M.ends e, w ∉ fc.rotate.verts}) := by
        simp only [mdeg, incEdges, card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        have h2 : ∀ e, (∑ v : {v : V // v ∉ fc.rotate.verts}, if v ∈ S2.ends e then (1 : ℕ) else 0) = 2 := by
          intro e; obtain ⟨u, w, huw, he⟩ := ends_eq_pair S2 e
          rw [← Finset.sum_filter]
          have hf : Finset.univ.filter (fun v => v ∈ S2.ends e) = {u, w} := by ext v; simp [he, Sym2.mem_iff]
          rw [hf, Finset.sum_const, card_pair huw, smul_eq_mul, mul_one]
        simp only [h2, Finset.sum_const, card_univ, smul_eq_mul, mul_comm]
      have hcardV2 : Fintype.card {v : V // v ∉ fc.rotate.verts} = 12 := by
        rw [Fintype.card_congr eV]; exact hcard1
      have h3 : ∑ v : {v : V // v ∉ fc.rotate.verts}, mdeg S2 v = 3 * 12 := by
        calc ∑ v, mdeg S2 v = ∑ _v : {v : V // v ∉ fc.rotate.verts}, 3 := Finset.sum_congr rfl (fun v _ => hcub2 v)
          _ = 3 * 12 := by rw [Finset.sum_const, card_univ, hcardV2, smul_eq_mul, mul_comm]
      omega
    have hχ2_bij : Function.Bijective χ2_inv :=
      (Fintype.bijective_iff_injective_and_card χ2_inv).mpr ⟨hχ2_inj, by rw [Fintype.card_fin, hcard_E2]⟩
    let χ2 : (Fin 2 ⊕ {e : E // ∀ w ∈ M.ends e, w ∉ fc.rotate.verts}) ≃ Fin 18 := (Equiv.ofBijective χ2_inv hχ2_bij).symm
    -- Helper: endpoints of Sum.inr e' in S2 map under ψ2 to Sym2.map ψT (S1.ends e)
    have hends_inr : ∀ {e} {e' : {e : E // ∀ w ∈ M.ends e, w ∉ fc.rotate.verts}},
        e = Sum.inr ⟨e'.1, fun w hw => hverts_eq ▸ e'.2 w hw⟩ →
        Sym2.map ψ2 (S2.ends (Sum.inr e')) = Sym2.map ψT (S1.ends e) := by
      intro e e' hspec
      have hval : Sym2.map eV (S2.ends (Sum.inr e')) = S1.ends e := by
        rw [hspec]
        apply Sym2.map.injective Subtype.val_injective
        rw [Sym2.map_map]
        change Sym2.map Subtype.val (liftSym2 e'.2) = Sym2.map Subtype.val (liftSym2 (fun w hw => hverts_eq ▸ e'.2 w hw))
        rw [map_val_liftSym2, map_val_liftSym2]
      change Sym2.map (ψT ∘ eV) _ = _
      rw [← Sym2.map_map, hval]
    -- Verify endpoint preservation: ∀ k : Fin 18, Sym2.map ψ2 (S2.ends (χ2_inv k)) = pTriSwappedEnd x u2 v2 k
    have hχ2_ends : ∀ k : Fin 18, Sym2.map ψ2 (S2.ends (χ2_inv k)) = pTriSwappedEnd x u2 v2 k := by
      intro k
      have hxlt : x.1 < 15 := x.2
      unfold pTriSwappedEnd
      dsimp only [χ2_inv]
      by_cases h17 : k.1 = 17
      · rw [if_pos h17, if_pos h17]
        have hS2_0 : Sym2.map eV (S2.ends (Sum.inl 0)) = s(⟨fc.b', fc.hb'_out⟩, ⟨fc.a', fc.ha'_out⟩) :=
          Sym2.map_mk ..
        change Sym2.map (ψT ∘ eV) _ = _
        rw [← Sym2.map_map, hS2_0, hrot0, Sym2.map_mk]
        have ha1' : ψT a1 = 10 := hψ2_a1
        rw [ha1']
      · rw [if_neg h17, if_neg h17]
        by_cases hkx : k.1 = x.1
        · rw [dif_pos hkx, if_pos hkx]
          have hS2_1 : Sym2.map eV (S2.ends (Sum.inl 1)) = s(⟨fc.c', fc.hc'_out⟩, ⟨fc.d', fc.hd'_out⟩) :=
            Sym2.map_mk ..
          change Sym2.map (ψT ∘ eV) _ = _
          rw [← Sym2.map_map, hS2_1, hrot1, Sym2.map_mk]
          have ha2' : ψT a2 = 11 := hψ2_a2
          rw [ha2']
        · rw [dif_neg hkx, if_neg hkx]
          by_cases h15 : k.1 = 15
          · rw [if_pos h15, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h15,
                hends_inr (hnot_inl eca heca_ne_ab heca_ne_oth).choose_spec, heca_ends, Sym2.map_mk]
            have ha1' : ψT a1 = 10 := hψ2_a1
            have ha3' : ψT a3 = 0 := hψ2_a3
            rw [ha1', ha3']
          · rw [if_neg h15]
            by_cases h16 : k.1 = 16
            · rw [if_pos h16, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h15, if_pos h16,
                  hends_inr (hnot_inl ebc hebc_ne_ab hebc_ne_oth).choose_spec, hebc_ends, Sym2.map_mk]
              have ha2' : ψT a2 = 11 := hψ2_a2
              have ha3' : ψT a3 = 0 := hψ2_a3
              rw [ha2', ha3', Sym2.eq_swap]
            · rw [if_neg h16]
              have hk15 : k.1 < 15 := by omega
              rw [dif_pos hk15, hends_inr (hnot_inl _ (hk_not_ab_oth ⟨k.1, hk15⟩ (fun heq => hkx (congrArg (Fin.val : Fin 15 → ℕ) heq))).1 (hk_not_ab_oth ⟨k.1, hk15⟩ (fun heq => hkx (congrArg (Fin.val : Fin 15 → ℕ) heq))).2).choose_spec]
              let kf : Fin 15 := ⟨k.1, hk15⟩
              let eC := χ.symm (fe.symm kf)
              have hχe : fe (χ eC) = kf := by simp [eC]
              have hPe : s((pEdgeEnds kf).1, (pEdgeEnds kf).2) =
                  Sym2.map (fv ∘ ψ) ((contractSide S1 T).ends eC) := by
                rw [← hχe, hfends (χ eC)]
                have := congrArg (Sym2.map fv) (hχ eC)
                simpa [Sym2.map_map, Sym2.map_mk] using this.symm
              -- Helper for cut edge endpoints
              have hcut_map : ∀ (fa : _) (hfaC' : {e // ∃ u ∈ T, u ∈ S1.ends e}) (a : {v : V // v ∉ fc.verts})
                  (ha_notT : a ∉ T) (hfac' : fa ∈ cutEdges S1 T) (haa : a ∈ S1.ends fa) (ha_eq : hfaC'.1 = fa)
                  (hk_val : kf = fe (χ hfaC')) (target_u : Fin 10),
                  s((pEdgeEnds kf).1, (pEdgeEnds kf).2) = s(0, target_u) →
                  Sym2.map ψT (S1.ends eC.1) = s(ψT a, ⟨target_u.1, by omega⟩) := by
                intro fa hfaC' a ha_notT hfac' haa ha_eq hk_val target_u hp_eq
                have heC_eq : eC = hfaC' := by
                  apply χ.injective; apply fe.injective; rw [hχe, hk_val]
                rw [heC_eq, ha_eq]
                obtain ⟨u, huT, v, hvT, hfe⟩ := (mem_cutEdges_iff S1 T fa).mp hfac'
                have hv_eq : a = v := by
                  rw [hfe, Sym2.mem_iff] at haa; rcases haa with rfl | rfl
                  · exact absurd huT ha_notT
                  · rfl
                subst hv_eq
                have hce : (contractSide S1 T).ends eC = s(some ⟨u, huT⟩, none) := by
                  rw [heC_eq]; dsimp only [contractSide]; rw [ha_eq, hfe, Sym2.map_mk, dif_pos huT, dif_neg hvT]
                rw [hce, Sym2.map_mk, Function.comp_apply, Function.comp_apply, hfvn, hp_eq] at hPe
                rw [Sym2.eq_iff] at hPe
                have hfu : fv (ψ (some ⟨u, huT⟩)) = target_u := by
                  rcases hPe with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact absurd (congrArg Fin.val h1.symm) (hfv_some_ne0 u huT)
                  · exact h2.symm
                rw [hfe, Sym2.map_mk, Sym2.eq_swap]
                have hψu : ψT u = ⟨target_u.1, by omega⟩ := by
                  dsimp only [ψT]; rw [dif_pos huT]; exact Fin.ext (congrArg (Fin.val : Fin 10 → ℕ) hfu)
                rw [hψu]
              by_cases hk0 : k.1 = 0
              · rw [if_pos hk0]
                have ha3nT : a3 ∉ T := mem_compl.mp (by rw [hTc_a]; simp)
                have hres := hcut_map fa3 hfa3C a3 ha3nT hfa3c hfa3_a rfl
                  (by rw [hfa3_0]; exact Fin.ext hk0) 1 (by rw [show kf = 0 from Fin.ext hk0]; decide)
                have ha3' : ψT a3 = 0 := hψ2_a3
                rw [hres, ha3']; rfl
              · rw [if_neg hk0]
                by_cases hk4 : k.1 = 4
                · rw [if_pos hk4]
                  have ha1nT : a1 ∉ T := mem_compl.mp (by rw [hTc_a]; simp)
                  have hres := hcut_map fa1 hfa1C a1 ha1nT hfa1c hfa1_a rfl
                    (by rw [hfa1_4]; exact Fin.ext hk4) 4 (by rw [show kf = 4 from Fin.ext hk4]; decide)
                  have ha1' : ψT a1 = 10 := hψ2_a1
                  rw [hres, ha1']; rfl
                · rw [if_neg hk4]
                  by_cases hk5 : k.1 = 5
                  · rw [if_pos hk5]
                    have ha2nT : a2 ∉ T := mem_compl.mp (by rw [hTc_a]; simp)
                    have hres := hcut_map fa2 hfa2C a2 ha2nT hfa2c hfa2_a rfl
                      (by rw [hfa2_5]; exact Fin.ext hk5) 5 (by rw [show kf = 5 from Fin.ext hk5]; decide)
                    have ha2' : ψT a2 = 11 := hψ2_a2
                    rw [hres, ha2']; rfl
                  · rw [if_neg hk5, if_neg h15, if_neg h16, dif_pos hk15]
                    -- eC is strictly inside T (not a cut edge, since kf ≠ 0, 4, 5)!
                    have heC_not_cut : eC.1 ∉ cutEdges S1 T := by
                      intro hcut_eC
                      have hmem_n : eC ∈ incEdges (contractSide S1 T) none :=
                        mem_filter.mpr ⟨mem_univ _, (mem_contractSide_none S1 T eC).mpr hcut_eC⟩
                      have hmem_st : χ eC ∈ pStar (ψ none) := by
                        rw [← hχ_star none]; exact mem_image.mpr ⟨eC, hmem_n, rfl⟩
                      have hkf_st : kf ∈ pStar 0 := by
                        rw [← hχe, pStar_iff_ends]
                        have h1 := (pStar_iff_ends (ψ none) (χ eC)).mp hmem_st
                        have h2 := hfends (χ eC)
                        have h0m : (0 : Fin 10) ∈ s((pEdgeEnds (fe (χ eC))).1, (pEdgeEnds (fe (χ eC))).2) := by
                          rw [h2, ← hfvn, Sym2.mem_iff]; rcases h1 with h | h <;> simp [h]
                        rw [Sym2.mem_iff] at h0m; exact h0m.imp Eq.symm Eq.symm
                      have h0eq : pStar 0 = {0, 4, 5} := rfl
                      rw [h0eq, mem_insert, mem_insert, mem_singleton] at hkf_st
                      rcases hkf_st with h | h | h
                      · exact hk0 (congrArg Fin.val h)
                      · exact hk4 (congrArg Fin.val h)
                      · exact hk5 (congrArg Fin.val h)
                    obtain ⟨u, huT, hue⟩ := eC.2
                    obtain ⟨v, huv, heuv⟩ := ends_eq_of_mem S1 hue
                    have hvT : v ∈ T := (endpoints_same_side S1 T heC_not_cut heuv).mp huT
                    have hce : (contractSide S1 T).ends eC = s(some ⟨u, huT⟩, some ⟨v, hvT⟩) := by
                      dsimp only [contractSide]; rw [heuv, Sym2.map_mk, dif_pos huT, dif_pos hvT]
                    rw [hce, Sym2.map_mk, Function.comp_apply, Function.comp_apply] at hPe
                    rw [heuv, Sym2.map_mk]
                    have hψu : ψT u = ⟨(fv (ψ (some ⟨u, huT⟩))).1, by omega⟩ := by simp [ψT, huT]
                    have hψv : ψT v = ⟨(fv (ψ (some ⟨v, hvT⟩))).1, by omega⟩ := by simp [ψT, hvT]
                    rw [hψu, hψv]
                    have hlift12 : Sym2.map (fun i : Fin 10 => (⟨i.1, by omega⟩ : Fin 12))
                        s((pEdgeEnds kf).1, (pEdgeEnds kf).2) =
                        Sym2.map (fun i : Fin 10 => (⟨i.1, by omega⟩ : Fin 12))
                        s(fv (ψ (some ⟨u, huT⟩)), fv (ψ (some ⟨v, hvT⟩))) := congrArg _ hPe
                    simpa [Sym2.map_mk] using hlift12.symm
    -- Finish Has3EC S2 and lift via lift_four_cycle_3EC
    have hS2_3ec : Has3EC S2 := by
      refine ⟨fun e => col (χ2 e), fun v => ?_⟩
      ext c0
      simp only [mem_image, incEdges, mem_filter, mem_univ, true_and, iff_true]
      simp only [checkTriSwap3EC, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq] at hcol
      obtain ⟨k, _, hkmem, hkcol⟩ := hcol (ψ2 v) (List.mem_finRange _) c0 (List.mem_finRange _)
      refine ⟨χ2.symm k, ?_, by rw [χ2.apply_symm_apply, hkcol]⟩
      have hm : ψ2 v ∈ Sym2.map ψ2 (S2.ends (χ2.symm k)) := by
        change ψ2 v ∈ Sym2.map ψ2 (S2.ends (χ2_inv k))
        rw [hχ2_ends k]; exact hkmem
      rw [Sym2.mem_map] at hm
      obtain ⟨u, hu, huv⟩ := hm
      exact ψ2.injective huv ▸ hu
    exact hasPetCol_of_has3EC M (lift_four_cycle_3EC M hcub hsimp fc.rotate hS2_3ec)
  -- Dispatch whichever of t12, t23, t31 is in {Sum.inl 0, Sum.inl 1} (orienting a1, a2 cleanly)
  have hdispatch : ∀ (a1 a2 a3 : {v : V // v ∉ fc.verts})
      (ha12 : a1 ≠ a2) (ha13 : a1 ≠ a3) (ha23 : a2 ≠ a3)
      (hTc_a : Tᶜ = {a1, a2, a3})
      (fa1 fa2 fa3 : (Fin 2 ⊕ {e : E // ∀ w ∈ M.ends e, w ∉ fc.verts}))
      (hfa1c : fa1 ∈ cutEdges S1 T) (hfa2c : fa2 ∈ cutEdges S1 T) (hfa3c : fa3 ∈ cutEdges S1 T)
      (hfa1_a : a1 ∈ S1.ends fa1) (hfa2_a : a2 ∈ S1.ends fa2) (hfa3_a : a3 ∈ S1.ends fa3)
      (hfa12 : fa1 ≠ fa2) (hfa13 : fa1 ≠ fa3) (hfa23 : fa2 ≠ fa3)
      (eab ebc eca : (Fin 2 ⊕ {e : E // ∀ w ∈ M.ends e, w ∉ fc.verts}))
      (heab_ends : S1.ends eab = s(a1, a2)) (hebc_ends : S1.ends ebc = s(a2, a3)) (heca_ends : S1.ends eca = s(a3, a1))
      (heab_01 : eab = Sum.inl 0 ∨ eab = Sum.inl 1), HasPetCol M := by
    intro a1 a2 a3 ha12 ha13 ha23 hTc_a fa1 fa2 fa3 hfa1c hfa2c hfa3c hfa1_a hfa2_a hfa3_a
      hfa12 hfa13 hfa23 eab ebc eca heab_ends hebc_ends heca_ends heab_01
    rcases heab_01 with h0 | h1
    · have heq : s(⟨fc.a', fc.ha'_out⟩, ⟨fc.d', fc.hd'_out⟩) = s(a1, a2) := by
        rw [← heab_ends, h0]; rfl
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha1', ha2'⟩ | ⟨ha1', ha2'⟩
      · exact hlift_oriented a1 a2 a3 ha12 ha13 ha23 hTc_a fa1 fa2 fa3 hfa1c hfa2c hfa3c
          hfa1_a hfa2_a hfa3_a hfa12 hfa13 hfa23 eab ebc eca heab_ends hebc_ends heca_ends (Or.inl h0)
          ⟨fc.b', fc.hb'_out⟩ ⟨fc.c', fc.hc'_out⟩
          (by rw [ha1', Sym2.eq_swap]) (by rw [ha2', Sym2.eq_swap]) (by rw [if_pos h0]; rfl)
      · exact hlift_oriented a2 a1 a3 ha12.symm ha23 ha13 (by rw [hTc_a, Finset.insert_comm a1 a2])
          fa2 fa1 fa3 hfa2c hfa1c hfa3c hfa2_a hfa1_a hfa3_a hfa12.symm hfa23 hfa13
          eab eca ebc (by rw [heab_ends, Sym2.eq_swap]) (by rw [heca_ends, Sym2.eq_swap]) (by rw [hebc_ends, Sym2.eq_swap])
          (Or.inl h0) ⟨fc.b', fc.hb'_out⟩ ⟨fc.c', fc.hc'_out⟩
          (by rw [ha1', Sym2.eq_swap]) (by rw [ha2', Sym2.eq_swap]) (by rw [if_pos h0]; rfl)
    · have heq : s(⟨fc.b', fc.hb'_out⟩, ⟨fc.c', fc.hc'_out⟩) = s(a1, a2) := by
        rw [← heab_ends, h1]; rfl
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha1', ha2'⟩ | ⟨ha1', ha2'⟩
      · exact hlift_oriented a1 a2 a3 ha12 ha13 ha23 hTc_a fa1 fa2 fa3 hfa1c hfa2c hfa3c
          hfa1_a hfa2_a hfa3_a hfa12 hfa13 hfa23 eab ebc eca heab_ends hebc_ends heca_ends (Or.inr h1)
          ⟨fc.a', fc.ha'_out⟩ ⟨fc.d', fc.hd'_out⟩
          (by rw [ha1']) (by rw [ha2']) (by rw [if_neg (by rw [h1]; intro hc; cases hc)]; rfl)
      · exact hlift_oriented a2 a1 a3 ha12.symm ha23 ha13 (by rw [hTc_a, Finset.insert_comm a1 a2])
          fa2 fa1 fa3 hfa2c hfa1c hfa3c hfa2_a hfa1_a hfa3_a hfa12.symm hfa23 hfa13
          eab eca ebc (by rw [heab_ends, Sym2.eq_swap]) (by rw [heca_ends, Sym2.eq_swap]) (by rw [hebc_ends, Sym2.eq_swap])
          (Or.inr h1) ⟨fc.a', fc.ha'_out⟩ ⟨fc.d', fc.hd'_out⟩
          (by rw [ha1']) (by rw [ha2']) (by rw [if_neg (by rw [h1]; intro hc; cases hc)]; rfl)
  rcases hex_tri with h12 | h23 | h31
  · exact hdispatch w1 w2 w3 hw12 hw13 hw23 hTc_eq f1 f2 f3 hf1c hf2c hf3c hw1f1 hw2f2 hw3f3
      hf12 hf13 hf23 t12 t23 t31 ht12_ends ht23_ends ht31_ends' h12
  · exact hdispatch w2 w3 w1 hw23 hw12.symm hw13.symm (by rw [hTc_eq, Finset.insert_comm w1 w2, Finset.pair_comm w1 w3])
      f2 f3 f1 hf2c hf3c hf1c hw2f2 hw3f3 hw1f1 hf23 hf12.symm hf13.symm
      t23 t31 t12 ht23_ends ht31_ends' ht12_ends h23
  · exact hdispatch w3 w1 w2 hw13.symm hw23.symm hw12 (by rw [hTc_eq, Finset.pair_comm w2 w3, Finset.insert_comm w1 w3])
      f3 f1 f2 hf3c hf1c hf2c hw3f3 hw1f1 hw2f2 hf13.symm hf23.symm hf12
      t31 t12 t23 ht31_ends' ht12_ends ht23_ends h31

/-- Theorem 4: Every bridgeless cubic multigraph on at most 16 vertices has a Petersen coloring. -/
theorem cubic_le_sixteen_hasPetCol
    (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : MGraph V E) (hcard : Fintype.card V ≤ 16) (hcub : IsCubic M) (hno1 : NoOneCut M) :
    HasPetCol M := by
  by_cases h14 : Fintype.card V ≤ 14
  · exact cubic_le_fourteen_hasPetCol (Fintype.card V) h14 V E M rfl hcub hno1
  have hev := even_card_of_isCubic M hcub
  have h16 : Fintype.card V = 16 := by rw [Nat.even_iff] at hev; omega
  -- 0-edge-cut reduction
  by_cases h0cut : ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ cutEdges M S = ∅
  · obtain ⟨S, hSne, hScne, h0⟩ := h0cut
    have h0c : cutEdges M Sᶜ = ∅ := by rw [cutEdges_compl]; exact h0
    have hp1 := restrictZeroCut_props M S h0 hcub hno1
    have hp2 := restrictZeroCut_props M Sᶜ h0c hcub hno1
    have hev1 : Even S.card := (Fintype.card_coe S) ▸ even_card_of_isCubic _ hp1.1
    have hev2 : Even Sᶜ.card := (Fintype.card_coe Sᶜ) ▸ even_card_of_isCubic _ hp2.1
    have hcomp := card_compl S
    have hSp := Finset.card_pos.mpr hSne; have hScp := Finset.card_pos.mpr hScne
    rw [Nat.even_iff] at hev1 hev2
    exact glue_zero_cut_PetCol M S h0
      (cubic_le_fourteen_hasPetCol S.card (by omega) _ _ _ (Fintype.card_coe S) hp1.1 hp1.2)
      (cubic_le_fourteen_hasPetCol Sᶜ.card (by omega) _ _ _ (Fintype.card_coe Sᶜ) hp2.1 hp2.2)
  have hno0 : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → cutEdges M S ≠ ∅ :=
    fun S h1 h2 h3 => h0cut ⟨S, h1, h2, h3⟩
  -- 2-edge-cut reduction
  by_cases h2cut : ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ (cutEdges M S).card = 2
  · obtain ⟨S, hSne, hScne, h2⟩ := h2cut
    obtain ⟨e1, e2, he12, hcut_eq⟩ := Finset.card_eq_two.mp h2
    obtain ⟨u1, hu1, v1, hv1, he1⟩ := (mem_cutEdges_iff M S e1).mp (by rw [hcut_eq]; simp)
    obtain ⟨u2, hu2, v2, hv2, he2⟩ := (mem_cutEdges_iff M S e2).mp (by rw [hcut_eq]; simp)
    obtain ⟨hu12, hv12⟩ := two_cut_distinct_ends M hcub hno1 S he12 hcut_eq hu1 hu2 hv1 hv2 he1 he2
    have hp1 := sideTwoCut_props M hcub hno1 S he12 hcut_eq hu1 hu2 hv1 hv2 he1 he2 hu12
    have hp2 := sideTwoCut_props M hcub hno1 Sᶜ he12 (by rw [cutEdges_compl]; exact hcut_eq)
      (mem_compl.mpr hv1) (mem_compl.mpr hv2) (by simpa using hu1) (by simpa using hu2)
      (by rw [he1, Sym2.eq_swap]) (by rw [he2, Sym2.eq_swap]) hv12
    have hev1 : Even S.card := (Fintype.card_coe S) ▸ even_card_of_isCubic _ hp1.1
    have hev2 : Even Sᶜ.card := (Fintype.card_coe Sᶜ) ▸ even_card_of_isCubic _ hp2.1
    have hcomp := card_compl S
    have hSp := Finset.card_pos.mpr hSne; have hScp := Finset.card_pos.mpr hScne
    rw [Nat.even_iff] at hev1 hev2
    exact glue_two_cut_PetCol M S hcut_eq hu1 hu2 hv1 hv2 he1 he2 hu12 hv12
      (cubic_le_fourteen_hasPetCol S.card (by omega) _ _ _ (Fintype.card_coe S) hp1.1 hp1.2)
      (cubic_le_fourteen_hasPetCol Sᶜ.card (by omega) _ _ _ (Fintype.card_coe Sᶜ) hp2.1 hp2.2)
  have hno2 : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → (cutEdges M S).card ≠ 2 :=
    fun S h1 h2 h3 => h2cut ⟨S, h1, h2, h3⟩
  have hsimp := simple_of_no_small_cuts M hcub hno1 hno0 hno2 (by omega)
  -- Nontrivial 3-edge-cut reduction
  by_cases h3cut : ∃ S : Finset V, 2 ≤ S.card ∧ 2 ≤ Sᶜ.card ∧ (cutEdges M S).card = 3
  · obtain ⟨S, hS2, hSc2, h3⟩ := h3cut
    have hp1 := contractSide_props M hcub hno1 S h3
    have hp2 := contractSide_props M hcub hno1 Sᶜ (by rw [cutEdges_compl]; exact h3)
    have hc1 : Fintype.card (Option {v : V // v ∈ S}) = S.card + 1 := by
      rw [Fintype.card_option, Fintype.card_coe]
    have hc2 : Fintype.card (Option {v : V // v ∈ Sᶜ}) = Sᶜ.card + 1 := by
      rw [Fintype.card_option, Fintype.card_coe]
    have hev1 : Even (S.card + 1) := hc1 ▸ even_card_of_isCubic _ hp1.1
    have hev2 : Even (Sᶜ.card + 1) := hc2 ▸ even_card_of_isCubic _ hp2.1
    have hcomp := card_compl S
    rw [Nat.even_iff] at hev1 hev2
    exact glue_three_cut_PetCol M S h3
      (cubic_le_fourteen_hasPetCol (S.card + 1) (by omega) _ _ _ hc1 hp1.1 hp1.2)
      (cubic_le_fourteen_hasPetCol (Sᶜ.card + 1) (by omega) _ _ _ hc2 hp2.1 hp2.2)
  have hno3 : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → (cutEdges M S).card ≠ 3 :=
    fun S h1 h2 h3 => h3cut ⟨S, h1, h2, h3⟩
  have htf := triangle_free_of_no_small_cuts M hcub hno1 hno0 hno2 hno3 (by omega)
  -- 4-cycle reduction on 16 vertices
  by_cases h4cyc : ∃ a b c d : V,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      adjM M a b ∧ adjM M b c ∧ adjM M c d ∧ adjM M d a
  · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ⟨eab, heab⟩, ⟨ebc, hebc⟩, ⟨ecd, hecd⟩, ⟨eda, heda⟩⟩ := h4cyc
    obtain ⟨fc⟩ := mkFourCycleData M hcub hsimp htf hab hac had hbc hbd hcd heab hebc hecd heda
    have hcub' := smoothFourCycle_isCubic M hcub hsimp fc
    have hno1' := smoothFourCycle_noOneCut M hcub hno1 hsimp hno2 hno3 fc
    have hc' : Fintype.card {v : V // v ∉ fc.verts} = 12 := by
      rw [card_compl_fourCycle_verts fc, h16]
    rcases cubic_twelve_classify (smoothFourCycle M fc) hc' hcub' hno1' with h3 | ⟨T, hTne, hTcne, h0⟩ | ⟨T, hT10, hTc2, h2⟩ | ⟨hsimp1, T, hT9, hTc3, h3, hpet⟩
    · exact hasPetCol_of_has3EC M (lift_four_cycle_3EC M hcub hsimp fc h3)
    · exact lift_four_cycle_zero_cut_12 M hcub hsimp hno0 fc hcub' hno1' hc' T hTne hTcne h0
    · exact lift_four_cycle_two_cut_12 M hcub hsimp fc hcub' hno1' T hT10 hTc2 h2
    · exact lift_four_cycle_three_cut_12 M hcub hsimp htf fc hcub' hsimp1 hc' T hT9 hTc3 h3 hpet
  · push Not at h4cyc
    have hG := cubicGirth5V_of_mgraph M hcub hsimp htf h4cyc
    obtain ⟨col, hcol⟩ := G5.girth5_even_ge12 hG (Or.inr (Or.inr h16)) allKernelCerts
    exact hasPetCol_of_has3EC M (has3EC_of_sym2_col M col hcol)

theorem subcubic_le_sixteen_hasPetPullback :
    ∀ (k : ℕ),
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (M : MGraph V E),
      NoOneCut M →
      (∀ v : V, mdeg M v = 2 ∨ mdeg M v = 3) →
      (Finset.univ.filter (fun v : V => mdeg M v = 3)).card ≤ 16 →
      (Finset.univ.filter (fun v : V => mdeg M v = 2)).card = k →
      HasPetPullback M := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V E _ _ _ _ M hno1 h23 h16 hk
    by_cases hk0 : k = 0
    · have hcub : IsCubic M := by
        intro v
        rcases h23 v with h2 | h3
        · exfalso
          have hmem : v ∈ Finset.univ.filter (fun w : V => mdeg M w = 2) := by simp [h2]
          have hpos : 0 < (Finset.univ.filter (fun w : V => mdeg M w = 2)).card :=
            Finset.card_pos.mpr ⟨v, hmem⟩
          omega
        · exact h3
      have hcardV : Fintype.card V ≤ 16 := by
        have : Finset.univ.filter (fun v : V => mdeg M v = 3) = Finset.univ := by
          ext v; simp [hcub v]
        rw [this, card_univ] at h16; exact h16
      exact hasPetPullback_of_hasPetCol M hcub
        (cubic_le_sixteen_hasPetCol V E M hcardV hcub hno1)
    · have hpos : 0 < (Finset.univ.filter (fun v : V => mdeg M v = 2)).card := by omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      have hu2 : mdeg M u = 2 := (mem_filter.mp hu).2
      obtain ⟨e1, e2, he12, hinc_u⟩ := Finset.card_eq_two.mp hu2
      have hu_iff : ∀ e : E, u ∈ M.ends e ↔ e = e1 ∨ e = e2 := by
        intro e
        have : e ∈ incEdges M u ↔ e ∈ ({e1, e2} : Finset E) := by rw [hinc_u]
        simpa [incEdges] using this
      obtain ⟨x, hxu, he1⟩ := ends_eq_of_mem M ((hu_iff e1).mpr (Or.inl rfl))
      obtain ⟨y, hyu, he2⟩ := ends_eq_of_mem M ((hu_iff e2).mpr (Or.inr rfl))
      by_cases hxy : x = y
      · -- Case 1: parallel edges e1, e2 between u and x
        subst y
        let U : Finset V := {u, x}
        have hcutU : cutEdges M U = ((incEdges M x).erase e1).erase e2 := by
          ext e
          simp only [mem_cutEdges_iff, mem_erase, incEdges, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨a, haU, b, hbU, hend⟩
            have he_ne1 : e ≠ e1 := by
              rintro rfl; rw [he1] at hend
              have : b ∈ s(u, x) := by rw [hend]; simp
              rw [Sym2.mem_iff] at this; rcases this with rfl | rfl <;> exact hbU (by simp [U])
            have he_ne2 : e ≠ e2 := by
              rintro rfl; rw [he2] at hend
              have : b ∈ s(u, x) := by rw [hend]; simp
              rw [Sym2.mem_iff] at this; rcases this with rfl | rfl <;> exact hbU (by simp [U])
            have hax : a = x := by
              simp only [U, mem_insert, mem_singleton] at haU
              rcases haU with rfl | rfl
              · exact absurd ((hu_iff e).mp (by rw [hend]; simp)) (by tauto)
              · rfl
            subst a
            exact ⟨he_ne2, he_ne1, by rw [hend]; simp⟩
          · rintro ⟨he_ne2, he_ne1, hxM⟩
            obtain ⟨b, hbx, hend⟩ := ends_eq_of_mem M hxM
            have hbu : b ≠ u := fun h => by
              have := (hu_iff e).mp (by rw [hend, h]; simp)
              tauto
            exact ⟨x, by simp [U], b, by simp [U, hbu, hbx], hend⟩
        have h1m : e1 ∈ incEdges M x := mem_filter.mpr ⟨mem_univ _, by rw [he1]; simp⟩
        have h2m : e2 ∈ (incEdges M x).erase e1 :=
          mem_erase.mpr ⟨he12.symm, mem_filter.mpr ⟨mem_univ _, by rw [he2]; simp⟩⟩
        have hcut_card : (cutEdges M U).card + 2 = mdeg M x := by
          rw [hcutU, card_erase_of_mem h2m, card_erase_of_mem h1m]
          unfold mdeg
          have : 2 ≤ (incEdges M x).card := by
            have hsub : ({e1, e2} : Finset E) ⊆ incEdges M x := by
              intro e he; simp only [mem_insert, mem_singleton] at he
              rcases he with rfl | rfl
              · exact h1m
              · exact (mem_erase.mp h2m).2
            exact (card_pair he12) ▸ card_le_card hsub
          omega
        rcases h23 x with hx2 | hx3
        · -- Isolated 2-cycle {u, x}: delete U and {e1, e2}
          have hcut0 : cutEdges M U = ∅ := card_eq_zero.mp (by omega)
          have hinc_x : incEdges M x = {e1, e2} := by
            apply Finset.eq_of_subset_of_card_le _ (by rw [card_pair he12, ← mdeg, hx2])
            intro e he
            by_contra hnot
            simp only [mem_insert, mem_singleton] at hnot
            have hm : e ∈ cutEdges M U := by
              rw [hcutU]; exact mem_erase.mpr ⟨by tauto, mem_erase.mpr ⟨by tauto, he⟩⟩
            rw [hcut0] at hm; cases hm
          have hx_iff : ∀ e : E, x ∈ M.ends e ↔ e = e1 ∨ e = e2 := by
            intro e
            have : e ∈ incEdges M x ↔ e ∈ ({e1, e2} : Finset E) := by rw [hinc_x]
            simpa [incEdges] using this
          have hnotU : ∀ e : E, e ≠ e1 ∧ e ≠ e2 → ∀ w ∈ M.ends e, w ∉ U := by
            intro e ⟨h1, h2⟩ w hw hwU
            simp only [U, mem_insert, mem_singleton] at hwU
            rcases hwU with rfl | rfl
            · exact absurd ((hu_iff e).mp hw) (by tauto)
            · exact absurd ((hx_iff e).mp hw) (by tauto)
          let M' : MGraph {v : V // v ∉ U} {e : E // e ≠ e1 ∧ e ≠ e2} :=
            { ends := fun e => liftSym2 (hnotU e.1 e.2)
              loopless := fun e => not_isDiag_liftSym2 _ (M.loopless e.1) }
          have hdeg_eq : ∀ v : {v : V // v ∉ U}, mdeg M' v = mdeg M v.1 := by
            intro v
            unfold mdeg
            apply Finset.card_bij (fun e _ => e.1)
            · intro e he
              rw [incEdges, mem_filter] at he ⊢
              exact ⟨mem_univ _, (mem_liftSym2 (hnotU e.1 e.2) v).mp he.2⟩
            · intro a _ b _ h; exact Subtype.ext h
            · intro e he
              rw [incEdges, mem_filter] at he
              have hne12 : e ≠ e1 ∧ e ≠ e2 := by
                constructor <;> rintro rfl
                · rw [he1, Sym2.mem_iff] at he; rcases he.2 with h | h <;> exact v.2 (by simp [U, h])
                · rw [he2, Sym2.mem_iff] at he; rcases he.2 with h | h <;> exact v.2 (by simp [U, h])
              exact ⟨⟨e, hne12⟩, mem_filter.mpr ⟨mem_univ _, (mem_liftSym2 (hnotU e hne12) v).mpr he.2⟩, rfl⟩
          have hno1' : NoOneCut M' := by
            intro T
            let T' : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
            have hT'out : ∀ w ∈ T', w ∉ U := fun w hw => by
              rw [mem_map] at hw; obtain ⟨a, _, rfl⟩ := hw; exact a.2
            have hmemT' : ∀ a : {v : V // v ∉ U}, a.1 ∈ T' ↔ a ∈ T := fun a => by simp [T']
            have hcard : (cutEdges M' T).card = (cutEdges M T').card := by
              apply Finset.card_bij (fun e _ => e.1)
              · intro e he
                obtain ⟨a, haT, b, hbT, hend⟩ := (mem_cutEdges_iff M' T e).mp he
                have haM : a.1 ∈ M.ends e.1 :=
                  (mem_liftSym2 (hnotU e.1 e.2) a).mp (by change a ∈ M'.ends e; rw [hend]; simp)
                have hbM : b.1 ∈ M.ends e.1 :=
                  (mem_liftSym2 (hnotU e.1 e.2) b).mp (by change b ∈ M'.ends e; rw [hend]; simp)
                have hab : a.1 ≠ b.1 := fun h => hbT (Subtype.ext h ▸ haT)
                exact (mem_cutEdges_iff M T' e.1).mpr ⟨a.1, (hmemT' a).mpr haT, b.1,
                  fun h => hbT ((hmemT' b).mp h), sym2_eq_of_mem_mem hab haM hbM⟩
              · intro a _ b _ h; exact Subtype.ext h
              · intro e he
                obtain ⟨a, haT', b, hbT', hend⟩ := (mem_cutEdges_iff M T' e).mp he
                have haU : a ∉ U := hT'out a haT'
                have hne12 : e ≠ e1 ∧ e ≠ e2 := by
                  constructor <;> rintro rfl
                  · have : a ∈ s(u, x) := by rw [← he1, hend]; simp
                    rw [Sym2.mem_iff] at this; rcases this with rfl | rfl <;> exact haU (by simp [U])
                  · have : a ∈ s(u, x) := by rw [← he2, hend]; simp
                    rw [Sym2.mem_iff] at this; rcases this with rfl | rfl <;> exact haU (by simp [U])
                have hbU : b ∉ U := hnotU e hne12 b (by rw [hend]; simp)
                refine ⟨⟨e, hne12⟩, ?_, rfl⟩
                have hab : (⟨a, haU⟩ : {v // v ∉ U}) ≠ ⟨b, hbU⟩ := fun h => by
                  have h' : a = b := congrArg Subtype.val h
                  exact hbT' (h' ▸ haT')
                exact (mem_cutEdges_iff M' T ⟨e, hne12⟩).mpr ⟨⟨a, haU⟩, (hmemT' _).mp haT',
                  ⟨b, hbU⟩, fun h => hbT' ((hmemT' _).mpr h),
                  sym2_eq_of_mem_mem hab ((mem_liftSym2 (hnotU e hne12) _).mpr (by rw [hend]; simp))
                    ((mem_liftSym2 (hnotU e hne12) _).mpr (by rw [hend]; simp))⟩
            rw [hcard]; exact hno1 T'
          have h16' : (Finset.univ.filter (fun v : {v : V // v ∉ U} => mdeg M' v = 3)).card ≤ 16 := by
            have hle : (Finset.univ.filter (fun v : {v : V // v ∉ U} => mdeg M' v = 3)).card ≤
                (Finset.univ.filter (fun v : V => mdeg M v = 3)).card := by
              apply Finset.card_le_card_of_injOn Subtype.val
              · intro v hv; simp only [mem_coe, mem_filter, mem_univ, true_and] at hv ⊢
                rw [← hdeg_eq v]; exact hv
              · intro a _ b _ h; exact Subtype.ext h
            omega
          have hk' : (Finset.univ.filter (fun v : {v : V // v ∉ U} => mdeg M' v = 2)).card = k - 2 := by
            have hbij : (Finset.univ.filter (fun v : {v : V // v ∉ U} => mdeg M' v = 2)).card =
                (((Finset.univ.filter (fun v : V => mdeg M v = 2)).erase u).erase x).card := by
              apply Finset.card_bij (fun v _ => v.1)
              · intro v hv
                simp only [mem_filter, mem_univ, true_and, hdeg_eq] at hv
                have hvu : v.1 ≠ u := fun h => v.2 (by simp [U, h])
                have hvx : v.1 ≠ x := fun h => v.2 (by simp [U, h])
                exact mem_erase.mpr ⟨hvx, mem_erase.mpr ⟨hvu, mem_filter.mpr ⟨mem_univ _, hv⟩⟩⟩
              · intro a _ b _ h; exact Subtype.ext h
              · intro v hv
                have hvx : v ≠ x := (mem_erase.mp hv).1
                have hvu : v ≠ u := (mem_erase.mp (mem_erase.mp hv).2).1
                have hv2 : mdeg M v = 2 := (mem_filter.mp (mem_erase.mp (mem_erase.mp hv).2).2).2
                have hvU : v ∉ U := by simp [U, hvu, hvx]
                exact ⟨⟨v, hvU⟩, mem_filter.mpr ⟨mem_univ _, by rw [hdeg_eq]; exact hv2⟩, rfl⟩
            have hxm : x ∈ (Finset.univ.filter (fun v : V => mdeg M v = 2)).erase u :=
              mem_erase.mpr ⟨hxu, mem_filter.mpr ⟨mem_univ _, hx2⟩⟩
            rw [hbij, card_erase_of_mem hxm, card_erase_of_mem hu, hk]; omega
          have h2le : 2 ≤ k := by
            have hsub : ({u, x} : Finset V) ⊆ Finset.univ.filter (fun v : V => mdeg M v = 2) := by
              intro w hw; simp only [mem_insert, mem_singleton] at hw
              rcases hw with rfl | rfl <;> simp [hu2, hx2]
            have := Finset.card_le_card hsub; rw [card_pair hxu.symm, hk] at this; exact this
          obtain ⟨φ', hφ'⟩ := ih (k - 2) (by omega) _ _ M' hno1' (fun v => hdeg_eq v ▸ h23 v.1) h16' hk'
          let φ : E → Fin 15 := fun e => if h : e ≠ e1 ∧ e ≠ e2 then φ' ⟨e, h⟩ else 0
          refine ⟨φ, fun K hK v => ?_⟩
          by_cases hvU : v ∈ U
          · simp only [U, mem_insert, mem_singleton] at hvU
            rcases hvU with rfl | rfl
            · exact even_filter_of_eq_on_two hinc_u he12 (by simp [φ])
            · exact even_filter_of_eq_on_two hinc_x he12 (by simp [φ])
          · have hce : ((incEdges M v).filter (fun e => φ e ∈ K)).card =
                ((incEdges M' ⟨v, hvU⟩).filter (fun e => φ' e ∈ K)).card := by
              symm
              apply Finset.card_bij (fun e _ => e.1)
              · intro e he
                simp only [mem_filter, incEdges, mem_univ, true_and] at he ⊢
                exact ⟨(mem_liftSym2 (hnotU e.1 e.2) ⟨v, hvU⟩).mp he.1, by simp [φ, e.2, he.2]⟩
              · intro a _ b _ h; exact Subtype.ext h
              · intro e he
                simp only [mem_filter, incEdges, mem_univ, true_and] at he
                have hne12 : e ≠ e1 ∧ e ≠ e2 := by
                  constructor <;> rintro rfl
                  · rw [he1, Sym2.mem_iff] at he; rcases he.1 with h | h <;> exact hvU (by simp [U, h])
                  · rw [he2, Sym2.mem_iff] at he; rcases he.1 with h | h <;> exact hvU (by simp [U, h])
                refine ⟨⟨e, hne12⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_liftSym2 (hnotU e hne12) ⟨v, hvU⟩).mpr he.1⟩, ?_⟩, rfl⟩
                simpa [φ, hne12] using he.2
            rw [hce]; exact hφ' K hK ⟨v, hvU⟩
        · exact absurd (by omega : (cutEdges M U).card = 1) (hno1 U)
      · -- Case 2: x ≠ y! Delete u and merge e1 = s(u,x), e2 = s(u,y) into none = s(x,y)
        have hnotu : ∀ e : E, e ≠ e1 ∧ e ≠ e2 → ∀ w ∈ M.ends e, w ≠ u := by
          intro e ⟨h1, h2⟩ w hw hwu; subst hwu; exact absurd ((hu_iff e).mp hw) (by tauto)
        let M' : MGraph {v : V // v ≠ u} (Option {e : E // e ≠ e1 ∧ e ≠ e2}) :=
          { ends := fun
              | none => s(⟨x, hxu⟩, ⟨y, hyu⟩)
              | some e => liftSym2 (hnotu e.1 e.2)
            loopless := fun
              | none => by simp [Sym2.mk_isDiag_iff, Subtype.ext_iff, hxy]
              | some e => not_isDiag_liftSym2 _ (M.loopless e.1) }
        have hinc_bij : ∀ (v : {v : V // v ≠ u}) (f_v : Option {e : E // e ≠ e1 ∧ e ≠ e2} → E),
            f_v = (fun | none => if v.1 = x then e1 else e2 | some e => e.1) →
            (∀ e ∈ incEdges M' v, f_v e ∈ incEdges M v.1) ∧
            (∀ a ∈ incEdges M' v, ∀ b ∈ incEdges M' v, f_v a = f_v b → a = b) ∧
            (∀ e ∈ incEdges M v.1, ∃ a ∈ incEdges M' v, f_v a = e) := by
          intro v f_v hf_eq
          subst hf_eq
          refine ⟨?_, ?_, ?_⟩
          · intro e he
            rw [incEdges, mem_filter] at he ⊢
            refine ⟨mem_univ _, ?_⟩
            cases e with
            | none =>
              have hv : v = ⟨x, hxu⟩ ∨ v = ⟨y, hyu⟩ := by simpa [M', Sym2.mem_iff] using he.2
              rcases hv with rfl | rfl
              · simp [he1]
              · dsimp only; rw [if_neg (Ne.symm hxy), he2]; simp
            | some e' => exact (mem_liftSym2 (hnotu e'.1 e'.2) v).mp he.2
          · intro a ha b hb hab
            cases a with
            | none =>
              cases b with
              | none => rfl
              | some b' =>
                dsimp only at hab
                split_ifs at hab
                · exact absurd hab.symm b'.2.1
                · exact absurd hab.symm b'.2.2
            | some a' =>
              cases b with
              | none =>
                dsimp only at hab
                split_ifs at hab
                · exact absurd hab a'.2.1
                · exact absurd hab a'.2.2
              | some b' => exact congrArg some (Subtype.ext hab)
          · intro e he
            rw [incEdges, mem_filter] at he
            by_cases h1 : e = e1
            · subst h1
              have hvx : v.1 = x := by
                rw [he1, Sym2.mem_iff] at he
                rcases he.2 with h | h
                · exact absurd h v.2
                · exact h
              refine ⟨none, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp [hvx]⟩
              have : v = ⟨x, hxu⟩ := Subtype.ext hvx
              rw [this]; simp [M']
            · by_cases h2 : e = e2
              · subst h2
                have hvy : v.1 = y := by
                  rw [he2, Sym2.mem_iff] at he
                  rcases he.2 with h | h
                  · exact absurd h v.2
                  · exact h
                refine ⟨none, mem_filter.mpr ⟨mem_univ _, ?_⟩, by dsimp only; rw [if_neg (fun h => hxy (h.symm.trans hvy))]⟩
                have : v = ⟨y, hyu⟩ := Subtype.ext hvy
                rw [this]; simp [M']
              · exact ⟨some ⟨e, h1, h2⟩,
                  mem_filter.mpr ⟨mem_univ _, (mem_liftSym2 (hnotu e ⟨h1, h2⟩) v).mpr he.2⟩, rfl⟩
        have hdeg_eq : ∀ v : {v : V // v ≠ u}, mdeg M' v = mdeg M v.1 := by
          intro v
          unfold mdeg
          let fv : Option {e : E // e ≠ e1 ∧ e ≠ e2} → E := fun
            | none => if v.1 = x then e1 else e2
            | some e' => e'.1
          obtain ⟨h1, h2, h3⟩ := hinc_bij v fv rfl
          exact Finset.card_bij (fun e _ => fv e) (fun e he => h1 e he)
            (fun a ha b hb h => h2 a ha b hb h) (fun e he => let ⟨a, ha, hfa⟩ := h3 e he; ⟨a, ha, hfa⟩)
        have hno1' : NoOneCut M' := by
          intro T
          let T0 : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
          let T' : Finset V := if ⟨x, hxu⟩ ∈ T then insert u T0 else T0
          have hmemT' : ∀ a : {v : V // v ≠ u}, a.1 ∈ T' ↔ a ∈ T := by
            intro a
            dsimp only [T']
            split_ifs with hxT
            · simp [T0, a.2]
            · simp [T0]
          have huT' : u ∈ T' ↔ ⟨x, hxu⟩ ∈ T := by
            dsimp only [T']
            split_ifs with hxT
            · simp [hxT]
            · simp only [hxT, iff_false, T0, mem_map]
              rintro ⟨a, _, ha⟩; exact a.2 ha
          have he1_not : e1 ∉ cutEdges M T' := by
            intro hc
            obtain ⟨a, ha, b, hb, hend⟩ := (mem_cutEdges_iff M T' e1).mp hc
            have hux_eq : (u ∈ T' ↔ x ∈ T') := by rw [huT', ← hmemT' ⟨x, hxu⟩]
            rw [he1, Sym2.eq_iff] at hend
            rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
          have hnone_iff : none ∈ cutEdges M' T ↔ e2 ∈ cutEdges M T' := by
            rw [mem_cutEdges_iff, mem_cutEdges_iff]
            constructor
            · rintro ⟨a, haT, b, hbT, hend⟩
              have hp : s(a, b) = s(⟨x, hxu⟩, ⟨y, hyu⟩) := hend.symm
              rw [Sym2.eq_iff] at hp
              rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨u, huT'.mpr haT, y, fun h => hbT ((hmemT' ⟨y, hyu⟩).mp h), he2⟩
              · exact ⟨y, (hmemT' ⟨y, hyu⟩).mpr haT, u, fun h => hbT (huT'.mp h), by rw [he2, Sym2.eq_swap]⟩
            · rintro ⟨a, haT', b, hbT', hend⟩
              have hp : s(a, b) = s(u, y) := hend.symm.trans he2
              rw [Sym2.eq_iff] at hp
              rcases hp with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
              · exact ⟨⟨x, hxu⟩, huT'.mp (ha_eq ▸ haT'), ⟨y, hyu⟩, fun h => (hb_eq ▸ hbT') ((hmemT' ⟨y, hyu⟩).mpr h), rfl⟩
              · exact ⟨⟨y, hyu⟩, (hmemT' ⟨y, hyu⟩).mp (ha_eq ▸ haT'), ⟨x, hxu⟩, fun h => (hb_eq ▸ hbT') (huT'.mpr h), Sym2.eq_swap⟩
          have hcard : (cutEdges M' T).card = (cutEdges M T').card := by
            apply Finset.card_bij (fun e _ => match e with | none => e2 | some e' => e'.1)
            · intro e he
              cases e with
              | none => exact hnone_iff.mp he
              | some e' =>
                obtain ⟨a, haT, b, hbT, hend⟩ := (mem_cutEdges_iff M' T (some e')).mp he
                have haM : a.1 ∈ M.ends e'.1 :=
                  (mem_liftSym2 (hnotu e'.1 e'.2) a).mp (by change a ∈ M'.ends (some e'); rw [hend]; simp)
                have hbM : b.1 ∈ M.ends e'.1 :=
                  (mem_liftSym2 (hnotu e'.1 e'.2) b).mp (by change b ∈ M'.ends (some e'); rw [hend]; simp)
                have hab : a.1 ≠ b.1 := fun h => hbT (Subtype.ext h ▸ haT)
                exact (mem_cutEdges_iff M T' e'.1).mpr ⟨a.1, (hmemT' a).mpr haT, b.1,
                  fun h => hbT ((hmemT' b).mp h), sym2_eq_of_mem_mem hab haM hbM⟩
            · intro a _ b _ hab
              cases a with
              | none =>
                cases b with
                | none => rfl
                | some b' => exact absurd hab.symm b'.2.2
              | some a' =>
                cases b with
                | none => exact absurd hab a'.2.2
                | some b' => exact congrArg some (Subtype.ext hab)
            · intro e he
              by_cases h1 : e = e1
              · subst h1; exact absurd he he1_not
              · by_cases h2 : e = e2
                · subst h2; exact ⟨none, hnone_iff.mpr he, rfl⟩
                · refine ⟨some ⟨e, h1, h2⟩, ?_, rfl⟩
                  obtain ⟨a, haT', b, hbT', hend⟩ := (mem_cutEdges_iff M T' e).mp he
                  have hau : a ≠ u := hnotu e ⟨h1, h2⟩ a (by rw [hend]; simp)
                  have hbu : b ≠ u := hnotu e ⟨h1, h2⟩ b (by rw [hend]; simp)
                  have hab : (⟨a, hau⟩ : {v // v ≠ u}) ≠ ⟨b, hbu⟩ := fun h => by
                    have h' : a = b := congrArg Subtype.val h
                    exact hbT' (h' ▸ haT')
                  exact (mem_cutEdges_iff M' T (some ⟨e, h1, h2⟩)).mpr ⟨⟨a, hau⟩, (hmemT' _).mp haT',
                    ⟨b, hbu⟩, fun h => hbT' ((hmemT' _).mpr h),
                    sym2_eq_of_mem_mem hab ((mem_liftSym2 (hnotu e ⟨h1, h2⟩) _).mpr (by rw [hend]; simp))
                      ((mem_liftSym2 (hnotu e ⟨h1, h2⟩) _).mpr (by rw [hend]; simp))⟩
          rw [hcard]; exact hno1 T'
        have h16' : (Finset.univ.filter (fun v : {v : V // v ≠ u} => mdeg M' v = 3)).card ≤ 16 := by
          have hle : (Finset.univ.filter (fun v : {v : V // v ≠ u} => mdeg M' v = 3)).card ≤
              (Finset.univ.filter (fun v : V => mdeg M v = 3)).card := by
            apply Finset.card_le_card_of_injOn Subtype.val
            · intro v hv; simp only [mem_coe, mem_filter, mem_univ, true_and] at hv ⊢
              rw [← hdeg_eq v]; exact hv
            · intro a _ b _ h; exact Subtype.ext h
          omega
        have hk' : (Finset.univ.filter (fun v : {v : V // v ≠ u} => mdeg M' v = 2)).card = k - 1 := by
          have hbij : (Finset.univ.filter (fun v : {v : V // v ≠ u} => mdeg M' v = 2)).card =
              ((Finset.univ.filter (fun v : V => mdeg M v = 2)).erase u).card := by
            apply Finset.card_bij (fun v _ => v.1)
            · intro v hv
              simp only [mem_filter, mem_univ, true_and, hdeg_eq] at hv
              exact mem_erase.mpr ⟨v.2, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
            · intro a _ b _ h; exact Subtype.ext h
            · intro v hv
              have hvu : v ≠ u := (mem_erase.mp hv).1
              have hv2 : mdeg M v = 2 := (mem_filter.mp (mem_erase.mp hv).2).2
              exact ⟨⟨v, hvu⟩, mem_filter.mpr ⟨mem_univ _, by rw [hdeg_eq]; exact hv2⟩, rfl⟩
          rw [hbij, card_erase_of_mem hu, hk]
        obtain ⟨φ', hφ'⟩ := ih (k - 1) (by omega) _ _ M' hno1' (fun v => hdeg_eq v ▸ h23 v.1) h16' hk'
        let φ : E → Fin 15 := fun e => if h : e ≠ e1 ∧ e ≠ e2 then φ' (some ⟨e, h⟩) else φ' none
        refine ⟨φ, fun K hK v => ?_⟩
        by_cases hvu : v = u
        · subst v; exact even_filter_of_eq_on_two hinc_u he12 (by simp [φ])
        · let v' : {w : V // w ≠ u} := ⟨v, hvu⟩
          let fv : Option {e : E // e ≠ e1 ∧ e ≠ e2} → E := fun
            | none => if v = x then e1 else e2
            | some e => e.1
          obtain ⟨h1, h2, h3⟩ := hinc_bij v' fv rfl
          have hφ_pres : ∀ a : Option {e : E // e ≠ e1 ∧ e ≠ e2}, φ (fv a) = φ' a := by
            intro a
            cases a with
            | none =>
              dsimp only [fv, φ]
              by_cases hvx : v = x
              · rw [if_pos hvx, dif_neg (fun h => h.1 rfl)]
              · rw [if_neg hvx, dif_neg (fun h => h.2 rfl)]
            | some e' =>
              dsimp only [fv, φ]; rw [dif_pos e'.2]
          have hce : ((incEdges M' v').filter (fun a => φ' a ∈ K)).card =
              ((incEdges M v).filter (fun e => φ e ∈ K)).card := by
            apply Finset.card_bij (fun a _ => fv a)
            · intro a ha
              rw [mem_filter] at ha ⊢
              exact ⟨h1 a ha.1, by rw [hφ_pres a]; exact ha.2⟩
            · intro a ha b hb hab
              exact h2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
            · intro e he
              rw [mem_filter] at he
              obtain ⟨a, ha_inc, rfl⟩ := h3 e he.1
              exact ⟨a, mem_filter.mpr ⟨ha_inc, by rw [← hφ_pres a]; exact he.2⟩, rfl⟩
          rw [← hce]; exact hφ' K hK v'

/-- Convert a finite simple graph to a loopless multigraph. -/
def mgraphOfSimpleGraph {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    MGraph V {e : Sym2 V // e ∈ G.edgeFinset} where
  ends e := e.1
  loopless e := G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp e.2)

lemma mdeg_mgraphOfSimpleGraph {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    mdeg (mgraphOfSimpleGraph G) v = G.degree v := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree]
  unfold mdeg
  apply Finset.card_bij (fun e _ => e.1)
  · intro e he
    rw [incEdges, mem_filter] at he
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨SimpleGraph.mem_edgeFinset.mp e.2, he.2⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro e he
    rw [SimpleGraph.mem_incidenceFinset] at he
    exact ⟨⟨e, SimpleGraph.mem_edgeFinset.mpr he.1⟩,
      mem_filter.mpr ⟨mem_univ _, he.2⟩, rfl⟩

lemma noOneCut_of_isBridgeless {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hb : G.IsBridgeless) :
    NoOneCut (mgraphOfSimpleGraph G) := by
  intro S hcard1
  obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hcard1
  obtain ⟨u, huS, v, hvS, hend⟩ := (mem_cutEdges_iff (mgraphOfSimpleGraph G) S e0).mp (by rw [he0]; simp)
  have he0_eq : e0.1 = s(u, v) := hend
  have huv_edge : s(u, v) ∈ G.edgeSet := he0_eq ▸ SimpleGraph.mem_edgeFinset.mp e0.2
  have hnb := hb s(u, v) huv_edge
  rw [SimpleGraph.isBridge_iff, not_not] at hnb
  obtain ⟨p⟩ := hnb
  have hstay : ∀ {a b : V}, (G.deleteEdges {s(u, v)}).Walk a b → a ∈ S → b ∈ S := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons a c b hac _ ih =>
      intro haS
      rw [SimpleGraph.deleteEdges_adj] at hac
      have hcS : c ∈ S := by
        by_contra hcnot
        let e' : {e : Sym2 V // e ∈ G.edgeFinset} := ⟨s(a, c), SimpleGraph.mem_edgeFinset.mpr hac.1⟩
        have hmem : e' ∈ cutEdges (mgraphOfSimpleGraph G) S :=
          (mem_cutEdges_iff (mgraphOfSimpleGraph G) S e').mpr ⟨a, haS, c, hcnot, rfl⟩
        rw [he0, mem_singleton] at hmem
        have hEq : s(a, c) = s(u, v) := (congrArg Subtype.val hmem).trans he0_eq
        exact hac.2 (by simp [hEq])
      exact ih hcS
  exact hvS (hstay p huS)

end PetH2


theorem OMA.solution :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H2_R3_H3_R1.H2 := by
  intro V _ _ G _ _ hb h23 h16 _
  let M := PetH2.mgraphOfSimpleGraph G
  have hno1 : PetH2.NoOneCut M := PetH2.noOneCut_of_isBridgeless G hb
  have h23' : ∀ v : V, PetH2.mdeg M v = 2 ∨ PetH2.mdeg M v = 3 := by
    intro v; rw [PetH2.mdeg_mgraphOfSimpleGraph G v]; exact h23 v
  have h16' : (Finset.univ.filter (fun v : V => PetH2.mdeg M v = 3)).card ≤ 16 := by
    have hfilt : Finset.univ.filter (fun v : V => PetH2.mdeg M v = 3) =
        Finset.univ.filter (fun v : V => G.degree v = 3) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, M, PetH2.mdeg_mgraphOfSimpleGraph]
    rw [hfilt]; omega
  obtain ⟨φM, hφM⟩ := PetH2.subcubic_le_sixteen_hasPetPullback
    (Finset.univ.filter (fun v : V => PetH2.mdeg M v = 2)).card V _ M hno1 h23' h16' rfl
  let φ : Sym2 V → Fin 15 := fun e => if h : e ∈ G.edgeFinset then φM ⟨e, h⟩ else 0
  refine ⟨φ, fun K hK v => ?_⟩
  have hce : ((G.edgeFinset.filter (fun e => φ e ∈ K)).filter (v ∈ ·)).card =
      ((PetH2.incEdges M v).filter (fun e => φM e ∈ K)).card := by
    symm
    apply Finset.card_bij (fun e _ => e.1)
    · intro e he
      simp only [Finset.mem_filter, PetH2.incEdges, Finset.mem_univ, true_and] at he ⊢
      refine ⟨⟨e.2, ?_⟩, he.1⟩
      dsimp only [φ]; rw [dif_pos e.2]; exact he.2
    · intro a _ b _ h; exact Subtype.ext h
    · intro e he
      simp only [Finset.mem_filter] at he
      refine ⟨⟨e, he.1.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩, ?_⟩, rfl⟩
      have h2 := he.1.2
      dsimp only [φ] at h2; rw [dif_pos he.1.1] at h2; exact h2
  rw [hce]
  exact hφM K hK v
