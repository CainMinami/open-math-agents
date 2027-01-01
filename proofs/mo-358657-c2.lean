import OMAStatements.S_mo_358657_c2

open OMA.S_mo_358657_c2

namespace Seven

/- 三角形的三个角、三条边的中点和重心。将重心插入不同的半边，
其余六个点的标号沿外周错开三位。 -/
abbrev Config := Fin 7 → ℤ × ℤ

def P : Config := ![(0, 0), (10, 2), (3, 0), (6, 0), (15, 3), (24, 6), (12, 3)]
def Q : Config := ![(15, 3), (10, 2), (24, 6), (12, 3), (0, 0), (3, 0), (6, 0)]

noncomputable def pts (u : Config) (i : Fin 7) : Point :=
  ((u i).1, (u i).2)

set_option maxHeartbeats 3000000 in
lemma simpleP : Simple (pts P) := by
  intro i j hij s t hs hs' ht ht' h
  have nextVertex (k : Fin 7) : P (k + 1) = ![(10, 2), (3, 0), (6, 0), (15, 3), (24, 6), (12, 3), (0, 0)] k := by
    fin_cases k <;> rfl
  unfold pts at h
  rw [nextVertex i, nextVertex j] at h
  fin_cases i <;> fin_cases j <;> norm_num at hij <;>
    norm_num [along, pts, P, Prod.mk.injEq, Fin.reduceFinMk] at h <;> linarith

set_option maxHeartbeats 3000000 in
lemma simpleQ : Simple (pts Q) := by
  intro i j hij s t hs hs' ht ht' h
  have nextVertex (k : Fin 7) : Q (k + 1) = ![(10, 2), (24, 6), (12, 3), (0, 0), (3, 0), (6, 0), (15, 3)] k := by
    fin_cases k <;> rfl
  unfold pts at h
  rw [nextVertex i, nextVertex j] at h
  fin_cases i <;> fin_cases j <;> norm_num at hij <;>
    norm_num [along, pts, Q, Prod.mk.injEq, Fin.reduceFinMk] at h <;> linarith

lemma distinctX (u : Config) (hu : ∀ i j, (u i).1 = (u j).1 → i = j) :
    Function.Injective (fun i => (pts u i).1) := by
  intro i j h
  exact hu i j (Int.cast_injective (α := ℝ) h)

noncomputable def polyP : Polygon 7 := ⟨pts P, simpleP, distinctX P (by decide)⟩
noncomputable def polyQ : Polygon 7 := ⟨pts Q, simpleQ, distinctX Q (by decide)⟩

/- 以整数作有限检查。对所有标号对，镜像关系相同，且每个镜像对
在两图中的连线平行。这一步保留同一角度发生的所有换位。 -/
def mirrorZ (u : Config) (i j : Fin 7) : Bool :=
  let line := Finset.univ.filter fun k =>
    ((u k).2 - (u i).2) * ((u j).1 - (u i).1) =
    ((u j).2 - (u i).2) * ((u k).1 - (u i).1)
  decide ((line.filter fun k => (u k).1 < (u i).1).card =
    (line.filter fun k => (u j).1 < (u k).1).card)

lemma mirror_cast (u : Config) (i j : Fin 7) :
    Mirrored (pts u) i j ↔ mirrorZ u i j = true := by
  simp [Mirrored, pts, mirrorZ, ← Int.cast_sub, ← Int.cast_mul]

set_option maxHeartbeats 2000000 in
lemma table : ∀ i j : Fin 7, i ≠ j →
    mirrorZ P i j = mirrorZ Q i j ∧ (mirrorZ P i j = true →
      ((P i).2 - (P j).2) * ((Q i).1 - (Q j).1) =
      ((Q i).2 - (Q j).2) * ((P i).1 - (P j).1)) := by
  decide +kernel

lemma parallel_proj (r : Circle) (a b c d : Point)
    (hab : a.1 ≠ b.1) (hcd : c.1 ≠ d.1)
    (h : (a.2 - b.2) * (c.1 - d.1) = (c.2 - d.2) * (a.1 - b.1)) :
    proj r a = proj r b ↔ proj r c = proj r d := by
  have hmul : (proj r a - proj r b) * (c.1 - d.1) =
      (proj r c - proj r d) * (a.1 - b.1) := by
    unfold proj
    linear_combination -(r : ℂ).im * h
  constructor
  · intro he
    rw [he, sub_self, zero_mul] at hmul
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul.symm).resolve_right (sub_ne_zero.mpr hab))
  · intro he
    rw [he, sub_self, zero_mul] at hmul
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hcd))

lemma entries (r : Circle) (i j : Fin 7) (hij : i ≠ j) :
    (proj r (pts P i) = proj r (pts P j) ∧ Mirrored (pts P) i j) ↔
    (proj r (pts Q i) = proj r (pts Q j) ∧ Mirrored (pts Q) i j) := by
  obtain ⟨hm, hd⟩ := table i j hij
  rw [mirror_cast, mirror_cast, ← hm]
  by_cases h : mirrorZ P i j = true
  · refine and_congr (parallel_proj r _ _ _ _ (polyP.property.2.ne hij)
      (polyQ.property.2.ne hij) ?_) Iff.rfl
    dsimp only [pts]
    exact_mod_cast hd h
  · simp [h]

lemma equal_records : rotationOrder polyP = rotationOrder polyQ := by
  ext ⟨r, σ⟩
  simp only [rotationOrder, Set.mem_ofPred_eq, polyP, polyQ]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun j =>
    forall_congr' fun hij => ?_
  rw [entries r i j hij]

/- 对应点必须保持中点关系。另由 P₅ − P₀ = (4 + i)(P₃ − P₀)，
相似变换后同样的复线性关系仍然成立。仅其横坐标就足以排除剩下的情形。 -/
def compatible (u : Config) : Bool :=
  decide ((u 0).1 + (u 3).1 = 2 * (u 2).1 ∧
    (u 5).1 - (u 0).1 = 4 * ((u 3).1 - (u 0).1) - ((u 3).2 - (u 0).2))

lemma incompatible (e : Equiv.Perm (Fin 7)) (he : BoundaryOrder e) :
    compatible (fun i => Q (e i)) = false := by
  obtain ⟨k, hk | hk⟩ := he
  · simp_rw [hk]
    exact (show ∀ z : Fin 7, compatible (fun i => Q (z + i)) = false by decide) k
  · simp_rw [hk]
    exact (show ∀ z : Fin 7, compatible (fun i => Q (z - i)) = false by decide) k

lemma not_similar : ¬ Similar polyP polyQ := by
  rintro ⟨e, he, a, b, x, y, _, h⟩
  have h0 := h 0
  have h2 := h 2
  have h3 := h 3
  have h5 := h 5
  have p0 : P 0 = (0, 0) := rfl
  have p2 : P 2 = (3, 0) := rfl
  have p3 : P 3 = (6, 0) := rfl
  have p5 : P 5 = (24, 6) := rfl
  norm_num [polyP, polyQ, pts, p0, p2, p3, p5, Prod.mk.injEq] at h0 h2 h3 h5
  have hbad := incompatible e he
  have hok : compatible (fun i => Q (e i)) = true := by
    unfold compatible
    rw [decide_eq_true_eq]
    change (Q (e 0)).1 + (Q (e 3)).1 = 2 * (Q (e 2)).1 ∧
      (Q (e 5)).1 - (Q (e 0)).1 =
        4 * ((Q (e 3)).1 - (Q (e 0)).1) - ((Q (e 3)).2 - (Q (e 0)).2)
    apply And.intro
    · apply Int.cast_injective (α := ℝ)
      push_cast
      linarith
    · apply Int.cast_injective (α := ℝ)
      push_cast
      linarith
  simp [hbad] at hok

end Seven

open Seven

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358657_c2.main) := by
  intro h
  apply not_similar
  apply h 7 (by decide) polyP polyQ
  refine ⟨1, 1, ⟨0, Or.inl (by simp)⟩, ?_⟩
  intro r σ
  simp [equal_records]
