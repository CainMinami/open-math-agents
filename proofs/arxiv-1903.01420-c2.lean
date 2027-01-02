import OMAStatements.S_arxiv_1903_01420_c2
import Mathlib

namespace OMAProof.S_arxiv_1903_01420_c2

open OMA.S_arxiv_1903_01420_c2

open Metric Topology

noncomputable def c (S ε : ℕ → ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | a, m + 1 => S a * (if m = 0 then 1 else ε a) * c S ε (a + 1) m

lemma c_gt {S S' ε : ℕ → ℝ} {i : ℕ} (h : ∀ j, j ≠ i → S' j = S j) :
    ∀ m a, i < a → c S' ε a m = c S ε a m := by
  intro m
  induction m with
  | zero => intro a _; simp [c]
  | succ m ih => intro a ha; simp only [c]; rw [h a (by omega), ih (a + 1) (by omega)]

lemma c_lt {S S' ε : ℕ → ℝ} {i : ℕ} (h : ∀ j, j ≠ i → S' j = S j)
    (h2 : ∀ j, j + 1 = i → S j = 0 ∨ ε j = 0) :
    ∀ m a, a < i → c S' ε a m = c S ε a m := by
  intro m
  induction m with
  | zero => intro a _; simp [c]
  | succ m ih =>
    intro a ha
    simp only [c]
    rw [h a (by omega)]
    by_cases hai : a + 1 = i
    · by_cases hm : m = 0
      · subst hm; simp [c]
      · rcases h2 a hai with h | h <;> simp [h, hm]
    · rw [ih (a + 1) (by omega)]

lemma c_eq {S S' ε : ℕ → ℝ} {i : ℕ} {t : ℝ} (h : ∀ j, j ≠ i → S' j = S j) (hi : S' i = S i + t)
    (h1 : S (i + 1) = 0 ∨ ε i = 1) (m : ℕ) :
    c S' ε i (m + 1) = c S ε i (m + 1) + t * c S ε (i + 1) m := by
  have e : ∀ m, c S' ε i (m + 1) = S' i * (if m = 0 then 1 else ε i) * c S' ε (i + 1) m :=
    fun _ => rfl
  have e' : ∀ m, c S ε i (m + 1) = S i * (if m = 0 then 1 else ε i) * c S ε (i + 1) m :=
    fun _ => rfl
  rw [e, e', hi, c_gt h m (i + 1) (by omega)]
  rcases m with _ | m
  · simp [c]
  · rcases h1 with h1 | h1
    · have : c S ε (i + 1) (m + 1) = 0 := by simp [c, h1]
      simp [this]
    · simp [h1]; ring

/-- block sums -/
noncomputable def sm {n d : ℕ} (Q : Fin d → Fin n) (t : Fin d → ℝ) (j : ℕ) : ℝ :=
  ∑ k, if (Q k : ℕ) = j then t k else 0

def Ord {n d : ℕ} (Q : Fin d → Fin n) (ε : ℕ → ℝ) : Prop :=
  ∀ k m, (Q m : ℕ) = Q k + 1 → (ε (Q k) = 1 ∧ k < m) ∨ (ε (Q k) = 0 ∧ m < k)

lemma entry {n : ℕ} (ε : ℕ → ℝ) : ∀ {d : ℕ} (Q : Fin d → Fin n) (t : Fin d → ℝ), Ord Q ε →
    ∀ a b : Fin (n + 1), f n d Q t a b =
      if (a : ℕ) ≤ b then c (sm Q t) ε a (b - a) else 0 := by
  intro d
  induction d with
  | zero =>
    intro Q t _ a b
    have hs : sm Q t = fun _ => 0 := by funext j; simp [sm]
    simp only [f, List.ofFn_zero, List.prod_nil, Matrix.one_apply, hs]
    by_cases h : a = b
    · subst h; simp [c]
    · have h' : (a : ℕ) ≠ b := fun h' => h (Fin.ext h')
      rw [if_neg h]
      split_ifs with h2
      · obtain ⟨m, hm⟩ : ∃ m, (b : ℕ) - a = m + 1 := ⟨b - a - 1, by omega⟩
        rw [hm]; simp [c]
      · rfl
  | succ d ih =>
    intro Q t hQ a b
    have hQ' : Ord (fun k => Q k.succ) ε := by
      intro k m hkm
      have := hQ k.succ m.succ hkm
      simpa using this
    have hf : f n (d + 1) Q t = x n (Q 0) (t 0) * f n d (fun k => Q k.succ) (fun k => t k.succ) := by
      simp [f, List.ofFn_succ]
    set S := sm (fun k => Q k.succ) (fun k => t k.succ) with hS
    have hs : ∀ j, sm Q t j = (if (Q 0 : ℕ) = j then t 0 else 0) + S j := by
      intro j; simp [sm, hS, Fin.sum_univ_succ]
    have g : ∀ j, j ≠ (Q 0 : ℕ) → sm Q t j = S j := by
      intro j hj; rw [hs, if_neg (Ne.symm hj), zero_add]
    have g0 : sm Q t (Q 0) = S (Q 0) + t 0 := by rw [hs, if_pos rfl, add_comm]
    have z : ∀ j, (∀ k : Fin d, (Q k.succ : ℕ) ≠ j) → S j = 0 := by
      intro j hj
      simp only [hS, sm]
      exact Finset.sum_eq_zero fun k _ => if_neg (hj k)
    have g1 : S ((Q 0 : ℕ) + 1) = 0 ∨ ε (Q 0) = 1 := by
      by_cases h : ∃ k : Fin d, (Q k.succ : ℕ) = Q 0 + 1
      · obtain ⟨k, hk⟩ := h
        rcases hQ 0 k.succ hk with h | h
        · exact Or.inr h.1
        · exact absurd h.2 (by simp)
      · exact Or.inl (z _ (fun k hk => h ⟨k, hk⟩))
    have g2 : ∀ j, j + 1 = (Q 0 : ℕ) → S j = 0 ∨ ε j = 0 := by
      intro j hj
      by_cases h : ∃ k : Fin d, (Q k.succ : ℕ) = j
      · obtain ⟨k, hk⟩ := h
        rcases hQ k.succ 0 (by omega) with h | h
        · exact absurd h.2 (by simp)
        · right; rw [← hk]; exact h.1
      · exact Or.inl (z _ (fun k hk => h ⟨k, hk⟩))
    rw [hf, x, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, ih _ _ hQ']
    by_cases ha : a = (Q 0).castSucc
    · subst ha
      rw [Matrix.single_mul_apply_same, ih _ _ hQ']
      simp only [Fin.val_castSucc, Fin.val_succ]
      by_cases hb : (Q 0 : ℕ) + 1 ≤ b
      · obtain ⟨m, hm⟩ : ∃ m, (b : ℕ) = Q 0 + 1 + m := ⟨b - (Q 0 + 1), by omega⟩
        rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
        have e1 : (b : ℕ) - Q 0 = m + 1 := by omega
        have e2 : (b : ℕ) - (Q 0 + 1) = m := by omega
        rw [e1, e2, c_eq g g0 g1]
      · rw [if_neg hb, mul_zero, add_zero]
        split_ifs with h
        · have : (b : ℕ) - Q 0 = 0 := by omega
          rw [this]; simp [c]
        · rfl
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ ha, add_zero]
      have ha' : (a : ℕ) ≠ Q 0 := fun h => ha (Fin.ext h)
      split_ifs
      · rcases lt_or_gt_of_ne ha' with h | h
        · rw [c_lt g g2 _ _ h]
        · rw [c_gt g _ _ h]
      · rfl

lemma exists_ord {n d : ℕ} {Q : Fin d → Fin n} (h : NotInterleaved Q) : ∃ ε, Ord Q ε := by
  classical
  refine ⟨fun i => if ∀ k m, (Q k : ℕ) = i → (Q m : ℕ) = i + 1 → k < m then 1 else 0, ?_⟩
  intro k m hkm
  by_cases h1 : ∀ k' m', (Q k' : ℕ) = Q k → (Q m' : ℕ) = Q k + 1 → k' < m'
  · left; exact ⟨if_pos h1, h1 k m rfl hkm⟩
  · right
    refine ⟨if_neg h1, ?_⟩
    rcases h (Q k) (Q m) hkm.symm with h2 | h2
    · exact absurd (fun k' m' hk hm => h2 k' m' (Fin.ext hk) (Fin.ext (by omega))) h1
    · exact h2 k m rfl rfl

lemma f_eq_iff {n d : ℕ} {Q : Fin d → Fin n} (h : NotInterleaved Q) (t t' : Fin d → ℝ) :
    f n d Q t = f n d Q t' ↔ ∀ j, sm Q t j = sm Q t' j := by
  obtain ⟨ε, hε⟩ := exists_ord h
  constructor
  · intro he j
    by_cases hj : j < n
    · have h1 := entry ε Q t hε (Fin.castSucc ⟨j, hj⟩) (Fin.succ ⟨j, hj⟩)
      have h2 := entry ε Q t' hε (Fin.castSucc ⟨j, hj⟩) (Fin.succ ⟨j, hj⟩)
      rw [he, h2] at h1
      simpa [c] using h1.symm
    · have : ∀ t : Fin d → ℝ, sm Q t j = 0 := fun t =>
        Finset.sum_eq_zero fun k _ => if_neg (by have := (Q k).is_lt; omega)
      rw [this, this]
  · intro hj
    have : sm Q t = sm Q t' := funext hj
    ext a b
    rw [entry ε Q t hε, entry ε Q t' hε, this]

section cell
variable {n d : ℕ} (Q : Fin d → Fin n) (S : Finset (Fin d))

noncomputable def Psi : (S → ℝ) →ₗ[ℝ] ({j // j ∈ S.image Q} → ℝ) where
  toFun u j := ∑ k : S, if Q k = j then u k else 0
  map_add' u v := by
    funext j; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  map_smul' r u := by
    funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

lemma Psi_surj : Function.Surjective (Psi Q S) := by
  classical
  intro w
  have hc : ∀ j : {j // j ∈ S.image Q}, ∃ k : S, Q k = j := by
    intro j
    obtain ⟨k, hk, hj⟩ := Finset.mem_image.1 j.2
    exact ⟨⟨k, hk⟩, hj⟩
  choose r hr using hc
  refine ⟨fun k => if k = r ⟨Q k, Finset.mem_image_of_mem Q k.2⟩ then
    w ⟨Q k, Finset.mem_image_of_mem Q k.2⟩ else 0, ?_⟩
  funext j
  change (∑ k : S, if Q k = j then _ else 0) = w j
  have key : ∀ k : S, ∀ hk : Q k = j, (⟨Q k, Finset.mem_image_of_mem Q k.2⟩ :
      {j // j ∈ S.image Q}) = j := fun k hk => Subtype.ext hk
  rw [Finset.sum_eq_single (r j)]
  · rw [if_pos (hr j), key _ (hr j), if_pos rfl]
  · intro k _ hk
    by_cases h : Q k = j
    · rw [if_pos h, key _ h, if_neg hk]
    · rw [if_neg h]
  · simp

lemma finrank_ker : Module.finrank ℝ (LinearMap.ker (Psi Q S)) = cellDim Q S := by
  have h := LinearMap.finrank_range_add_finrank_ker (Psi Q S)
  rw [LinearMap.range_eq_top.2 (Psi_surj Q S), finrank_top] at h
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  unfold cellDim; omega

noncomputable def ext0 : (S → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun u k := if h : k ∈ S then u ⟨k, h⟩ else 0
  map_add' u v := by funext k; by_cases h : k ∈ S <;> simp [h]
  map_smul' r u := by funext k; by_cases h : k ∈ S <;> simp [h]

lemma ext0_mem (u : S → ℝ) (k : S) : ext0 S u k = u k := by simp [ext0]
lemma ext0_not (u : S → ℝ) {k : Fin d} (h : k ∉ S) : ext0 S u k = 0 := by simp [ext0, h]

lemma sm_ext0 (u : S → ℝ) (j : ℕ) : sm Q (ext0 S u) j = ∑ k : S, if (Q k : ℕ) = j then u k else 0 := by
  have h1 : sm Q (ext0 S u) j = ∑ k ∈ S, if (Q k : ℕ) = j then ext0 S u k else 0 := by
    unfold sm
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro k _ hk
    rw [ext0_not S u hk]; simp
  rw [h1, ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun k _ => by rw [ext0_mem]

lemma mem_ker_iff (u : S → ℝ) : u ∈ LinearMap.ker (Psi Q S) ↔ ∀ j, sm Q (ext0 S u) j = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h j
    rw [sm_ext0]
    by_cases hj : ∃ k ∈ S, (Q k : ℕ) = j
    · obtain ⟨k, hk, rfl⟩ := hj
      have := congrFun h ⟨Q k, Finset.mem_image_of_mem Q hk⟩
      simpa [Psi, Fin.ext_iff] using this
    · exact Finset.sum_eq_zero fun k _ => if_neg fun h => hj ⟨k, k.2, h⟩
  · intro h
    funext j
    have := h (j : Fin n)
    rw [sm_ext0] at this
    simpa [Psi, Fin.ext_iff] using this

lemma sm_add (t t' : Fin d → ℝ) (j : ℕ) : sm Q (t + t') j = sm Q t j + sm Q t' j := by
  unfold sm; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

end cell

/-- closed face -/
def face {n d : ℕ} (Q : Fin d → Fin n) (t0 : Fin d → ℝ) (S : Finset (Fin d)) : Set (Fin d → ℝ) :=
  {t | (∀ k, 0 ≤ t k) ∧ (∀ k, k ∉ S → t k = 0) ∧ ∀ j, sm Q t j = sm Q t0 j}

lemma mem_stratum {n d : ℕ} {Q : Fin d → Fin n} (h : NotInterleaved Q)
    {p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {t0 : Fin d → ℝ} (h0 : t0 ∈ fiber Q p)
    (S : Finset (Fin d)) (t : Fin d → ℝ) : t ∈ stratum Q p S ↔
      (∀ k ∈ S, 0 < t k) ∧ (∀ k, k ∉ S → t k = 0) ∧ ∀ j, sm Q t j = sm Q t0 j := by
  have hp := h0.2
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun k hk => (h3 k).2 hk, fun k hk => ?_, ?_⟩
    · exact le_antisymm (not_lt.1 fun h => hk ((h3 k).1 h)) (h1 k)
    · rw [← f_eq_iff h, h2, hp]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun k => ?_, by rw [(f_eq_iff h t t0).2 h3, hp]⟩, fun k => ?_⟩
    · by_cases hk : k ∈ S
      · exact (h1 k hk).le
      · exact (h2 k hk).ge
    · constructor
      · intro hk; by_contra hn; rw [h2 k hn] at hk; exact lt_irrefl _ hk
      · exact h1 k

lemma sm_bound {n d : ℕ} (Q : Fin d → Fin n) {t : Fin d → ℝ} (ht : ∀ k, 0 ≤ t k) (k : Fin d) :
    t k ≤ sm Q t (Q k) := by
  unfold sm
  have := Finset.single_le_sum (f := fun m => if (Q m : ℕ) = Q k then t m else 0)
    (fun m _ => by split_ifs; exacts [ht m, le_rfl]) (Finset.mem_univ k)
  simpa using this

lemma cont_sm {n d : ℕ} (Q : Fin d → Fin n) (j : ℕ) : Continuous fun t => sm Q t j := by
  unfold sm
  refine continuous_finsetSum _ fun k _ => ?_
  split_ifs
  · exact continuous_apply k
  · exact continuous_const

lemma face_closed {n d : ℕ} (Q : Fin d → Fin n) (t0 : Fin d → ℝ) (S : Finset (Fin d)) :
    IsClosed (face Q t0 S) := by
  have : face Q t0 S = (⋂ k, {t | 0 ≤ t k}) ∩ ((⋂ k, ⋂ (_ : k ∉ S), {t | t k = 0}) ∩
      ⋂ j, {t | sm Q t j = sm Q t0 j}) := by
    ext t; simp [face]
  rw [this]
  refine (isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)).inter
    ((isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply k) continuous_const).inter
    (isClosed_iInter fun j => isClosed_eq (cont_sm Q j) continuous_const))

lemma closure_stratum {n d : ℕ} {Q : Fin d → Fin n} (h : NotInterleaved Q)
    {p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {S : Finset (Fin d)} {t0 : Fin d → ℝ}
    (h0 : t0 ∈ stratum Q p S) : closure (stratum Q p S) = face Q t0 S := by
  have hm := mem_stratum h h0.1 S
  apply subset_antisymm
  · refine closure_minimal ?_ (face_closed Q t0 S)
    intro t ht
    exact ⟨ht.1.1, ((hm t).1 ht).2⟩
  · intro t ht
    have h0' := (hm t0).1 h0
    have hlim : Filter.Tendsto (fun e : ℝ => (1 - e) • t + e • t0) (𝓝[>] 0) (𝓝 t) := by
      have : Filter.Tendsto (fun e : ℝ => (1 - e) • t + e • t0) (𝓝 0) (𝓝 ((1 - 0 : ℝ) • t + (0:ℝ) • t0)) := by
        apply Continuous.tendsto; fun_prop
      simp only [sub_zero, one_smul, zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with e he
    rw [hm]
    have hs : ∀ (r : ℝ) (u : Fin d → ℝ) j, sm Q (r • u) j = r * sm Q u j := by
      intro r u j; unfold sm; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun j => ?_⟩
    · have := ht.1 k
      have := h0'.1 k hk
      have := he.1
      have := he.2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : 0 ≤ (1 - e) * t k := mul_nonneg (by linarith) (ht.1 k)
      have : 0 < e * t0 k := mul_pos (by linarith) (by assumption)
      linarith
    · simp [ht.2.1 k hk, h0'.2.1 k hk]
    · rw [sm_add, hs, hs, ht.2.2]; ring

lemma cell_ball {n d : ℕ} {Q : Fin d → Fin n} (h : NotInterleaved Q)
    {p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {S : Finset (Fin d)}
    (hne : (stratum Q p S).Nonempty) :
    ∃ φ : EuclideanSpace ℝ (Fin (cellDim Q S)) → (Fin d → ℝ), IsClosedEmbedding φ ∧
      φ '' ball 0 1 = stratum Q p S ∧ φ '' closedBall 0 1 = closure (stratum Q p S) := by
  obtain ⟨t0, h0⟩ := hne
  have hm := mem_stratum h h0.1 S
  have h0' := (hm t0).1 h0
  let D := LinearMap.ker (Psi Q S)
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin (cellDim Q S))) = Module.finrank ℝ D := by
    rw [finrank_euclideanSpace_fin]; exact (finrank_ker Q S).symm
  let Λ : EuclideanSpace ℝ (Fin (cellDim Q S)) ≃L[ℝ] D := ContinuousLinearEquiv.ofFinrankEq hfr
  let A : EuclideanSpace ℝ (Fin (cellDim Q S)) →ₗ[ℝ] (Fin d → ℝ) :=
    (ext0 S).comp (D.subtype.comp Λ.toLinearEquiv.toLinearMap)
  have hAinj : Function.Injective A := by
    intro u v huv
    apply Λ.injective
    apply Subtype.ext
    funext k
    have := congrFun huv k
    simpa [A, ext0_mem] using this
  have hAemb : IsClosedEmbedding A :=
    LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hAinj)
  let g : EuclideanSpace ℝ (Fin (cellDim Q S)) → (Fin d → ℝ) := fun u => t0 + A u
  have hg : IsClosedEmbedding g := (Homeomorph.addLeft t0).isClosedEmbedding.comp hAemb
  have hoff : ∀ u k, k ∉ S → g u k = 0 := by
    intro u k hk
    simp only [g, Pi.add_apply, h0'.2.1 k hk, zero_add]
    exact ext0_not S _ hk
  have hsum : ∀ u j, sm Q (g u) j = sm Q t0 j := by
    intro u j
    simp only [g]
    rw [sm_add]
    have := (mem_ker_iff Q S (Λ u : S → ℝ)).1 (Λ u).2 j
    simpa [A] using this
  have hrange : ∀ t : Fin d → ℝ, (∀ k, k ∉ S → t k = 0) → (∀ j, sm Q t j = sm Q t0 j) →
      ∃ u, g u = t := by
    intro t h1 h2
    let w : S → ℝ := fun k => t k - t0 k
    have hw : t = t0 + ext0 S w := by
      funext k
      by_cases hk : k ∈ S
      · have := ext0_mem S w ⟨k, hk⟩
        simp only [Pi.add_apply]; rw [this]; simp [w]
      · simp [ext0_not S w hk, h1 k hk, h0'.2.1 k hk]
    have hwD : w ∈ D := by
      rw [mem_ker_iff]; intro j
      have := h2 j
      rw [hw, sm_add] at this; linarith
    refine ⟨Λ.symm ⟨w, hwD⟩, ?_⟩
    rw [hw]; simp [g, A]
  let O : Set (EuclideanSpace ℝ (Fin (cellDim Q S))) := g ⁻¹' stratum Q p S
  have hO : O = ⋂ k ∈ S, {u | 0 < g u k} := by
    ext u
    simp only [O, Set.mem_preimage, hm, Set.mem_iInter]
    exact ⟨fun h k hk => h.1 k hk, fun h => ⟨h, hoff u, hsum u⟩⟩
  have hgO : g '' O = stratum Q p S := by
    rw [Set.image_preimage_eq_iff]
    intro t ht
    obtain ⟨u, hu⟩ := hrange t ((hm t).1 ht).2.1 ((hm t).1 ht).2.2
    exact ⟨u, hu⟩
  have hopen : IsOpen O := by
    rw [hO]
    refine isOpen_biInter_finset fun k _ => isOpen_lt continuous_const ?_
    exact (continuous_apply k).comp hg.continuous
  have hconv : Convex ℝ O := by
    rw [hO]
    refine convex_iInter₂ fun k _ => ?_
    intro u hu v hv a b ha hb hab
    simp only [Set.mem_ofPred_eq, g, Pi.add_apply, map_add, map_smul, Pi.smul_apply, smul_eq_mul] at *
    have e : t0 k + (a * A u k + b * A v k) = a * (t0 k + A u k) + b * (t0 k + A v k) := by
      have : t0 k = (a + b) * t0 k := by rw [hab, one_mul]
      nlinarith
    rw [e]
    rcases ha.eq_or_lt with h | h
    · subst h
      have : b = 1 := by linarith
      subst this; simpa using hv
    · have := mul_pos h hu
      have := mul_nonneg hb hv.le
      linarith
  have hbdd : Bornology.IsBounded O := by
    have h1 : Bornology.IsBounded (face Q t0 S) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨∑ k, sm Q t0 (Q k), fun t ht => ?_⟩
      have hnn : ∀ k, 0 ≤ sm Q t0 (Q k) := fun k => by
        rw [← ht.2.2]; exact (ht.1 k).trans (sm_bound Q ht.1 k)
      rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun k _ => hnn k)]
      intro k
      rw [Real.norm_of_nonneg (ht.1 k)]
      refine ((sm_bound Q ht.1 k).trans_eq (ht.2.2 _)).trans ?_
      exact Finset.single_le_sum (f := fun k => sm Q t0 (Q k)) (fun k _ => hnn k) (Finset.mem_univ k)
    have h2 : IsCompact (face Q t0 S) := isCompact_of_isClosed_isBounded (face_closed Q t0 S) h1
    have h3 := hg.isCompact_preimage h2
    refine h3.isBounded.subset (Set.preimage_mono ?_)
    rw [← closure_stratum h h0]; exact subset_closure
  have hOne : (interior O).Nonempty := by
    rw [hopen.interior_eq]
    refine ⟨0, ?_⟩
    change g 0 ∈ stratum Q p S
    simpa [g] using h0
  obtain ⟨H, H1, H2, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hOne hbdd
  rw [hopen.interior_eq] at H1
  refine ⟨g ∘ H.symm, hg.comp H.symm.isClosedEmbedding, ?_, ?_⟩
  · rw [← H1, Set.image_comp, ← Set.image_comp H.symm H]
    simp [hgO]
  · rw [← H2, Set.image_comp, ← Set.image_comp H.symm H]
    simp only [Homeomorph.symm_comp_self, Set.image_id]
    rw [← hgO, ← hg.closure_image_eq]

lemma image_eq {n d : ℕ} {Q : Fin d → Fin n} (h : NotInterleaved Q)
    {p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {S T : Finset (Fin d)}
    (hS : (stratum Q p S).Nonempty) (hT : (stratum Q p T).Nonempty) :
    S.image Q ⊆ T.image Q := by
  obtain ⟨s, hs⟩ := hS
  obtain ⟨t, ht⟩ := hT
  intro j hj
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
  have h1 := ((mem_stratum h ht.1 S s).1 hs).2.2 (Q k)
  have h2 : 0 < sm Q s (Q k) := lt_of_lt_of_le ((hs.2 k).2 hk) (sm_bound Q hs.1.1 k)
  by_contra hn
  have h3 : sm Q t (Q k) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    split_ifs with hm
    · by_contra h0
      have : 0 < t m := lt_of_le_of_ne (ht.1.1 m) (Ne.symm h0)
      exact hn (Finset.mem_image.2 ⟨m, (ht.2 m).1 this, Fin.ext hm⟩)
    · rfl
  linarith

theorem final : ∀ (n d : ℕ) (Q : Fin d → Fin n), NotInterleaved Q →
    ∀ p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
    (fiber Q p = ⋃ S, stratum Q p S) ∧
    (∀ S, (stratum Q p S).Nonempty →
      ∃ φ : EuclideanSpace ℝ (Fin (cellDim Q S)) → (Fin d → ℝ), Topology.IsClosedEmbedding φ ∧
        φ '' Metric.ball 0 1 = stratum Q p S ∧
        φ '' Metric.closedBall 0 1 = closure (stratum Q p S)) ∧
    (∀ S, (stratum Q p S).Nonempty → closure (stratum Q p S) = ⋃ T ⊆ S, stratum Q p T) ∧
    (∀ S T, (stratum Q p S).Nonempty → (stratum Q p T).Nonempty → T ⊂ S →
      cellDim Q T < cellDim Q S) ∧
    ((fiber Q p).Nonempty → ∃ S, (stratum Q p S).Nonempty ∧ closure (stratum Q p S) = fiber Q p) := by
  classical
  intro n d Q h p
  have hcov : ∀ t ∈ fiber Q p, t ∈ stratum Q p (Finset.univ.filter fun k => 0 < t k) :=
    fun t ht => ⟨ht, fun k => by simp⟩
  refine ⟨?_, fun S hS => cell_ball h hS, ?_, ?_, ?_⟩
  · ext t
    simp only [Set.mem_iUnion]
    exact ⟨fun ht => ⟨_, hcov t ht⟩, fun ⟨S, hS⟩ => hS.1⟩
  · rintro S ⟨t0, h0⟩
    rw [closure_stratum h h0]
    ext t
    simp only [Set.mem_iUnion]
    constructor
    · intro ht
      have htf : t ∈ fiber Q p := ⟨ht.1, by rw [(f_eq_iff h t t0).2 ht.2.2]; exact h0.1.2⟩
      refine ⟨_, ?_, hcov t htf⟩
      intro k hk
      by_contra hn
      have := (Finset.mem_filter.1 hk).2
      rw [ht.2.1 k hn] at this
      exact lt_irrefl _ this
    · rintro ⟨T, hT, ht⟩
      have h1 := (mem_stratum h h0.1 T t).1 ht
      exact ⟨ht.1.1, fun k hk => h1.2.1 k fun hk' => hk (hT hk'), h1.2.2⟩
  · intro S T hS hT hTS
    have h1 := image_eq h hS hT
    have h2 := Finset.card_le_card h1
    have h3 := Finset.card_lt_card hTS
    have h4 : (T.image Q).card ≤ T.card := Finset.card_image_le
    have h5 := Finset.card_le_card (Finset.image_subset_image (f := Q) hTS.1)
    unfold cellDim; omega
  · rintro ⟨t0, h0⟩
    -- the largest support
    let S : Finset (Fin d) := Finset.univ.filter fun k => 0 < sm Q t0 (Q k)
    let cnt : Fin d → ℝ := fun k => ((Finset.univ.filter fun m => Q m = Q k).card : ℝ)
    have hcnt : ∀ k, 0 < cnt k := fun k => by
      have : 0 < (Finset.univ.filter fun m => Q m = Q k).card :=
        Finset.card_pos.2 ⟨k, by simp⟩
      exact Nat.cast_pos.2 this
    have hnn : ∀ k, 0 ≤ sm Q t0 (Q k) := fun k => (h0.1 k).trans (sm_bound Q h0.1 k)
    let t : Fin d → ℝ := fun k => sm Q t0 (Q k) / cnt k
    have ht : t ∈ stratum Q p S := by
      rw [mem_stratum h h0]
      refine ⟨fun k hk => div_pos (Finset.mem_filter.1 hk).2 (hcnt k), fun k hk => ?_, fun j => ?_⟩
      · have : sm Q t0 (Q k) = 0 :=
          le_antisymm (not_lt.1 fun h => hk (Finset.mem_filter.2 ⟨Finset.mem_univ k, h⟩)) (hnn k)
        simp [t, this]
      · by_cases hj : ∃ k, (Q k : ℕ) = j
        · obtain ⟨k, rfl⟩ := hj
          have e : sm Q t (Q k) = ∑ m, if Q m = Q k then t k else 0 := by
            unfold sm
            refine Finset.sum_congr rfl fun m _ => ?_
            by_cases hm : Q m = Q k
            · simp [hm, t, cnt]
            · rw [if_neg hm, if_neg fun h => hm (Fin.ext h)]
          rw [e, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          exact mul_div_cancel₀ _ (hcnt k).ne'
        · have z : ∀ u : Fin d → ℝ, sm Q u j = 0 := fun u =>
            Finset.sum_eq_zero fun k _ => if_neg fun h => hj ⟨k, h⟩
          rw [z, z]
    refine ⟨S, ⟨t, ht⟩, ?_⟩
    have hs := ((mem_stratum h h0 S t).1 ht).2.2
    rw [closure_stratum h ht]
    ext u
    constructor
    · intro hu
      exact ⟨hu.1, by rw [(f_eq_iff h u t0).2 fun j => (hu.2.2 j).trans (hs j)]; exact h0.2⟩
    · intro hu
      have hu' : ∀ j, sm Q u j = sm Q t0 j := by rw [← f_eq_iff h, hu.2, h0.2]
      refine ⟨hu.1, fun k hk => ?_, fun j => (hu' j).trans (hs j).symm⟩
      have h1 : ¬ 0 < sm Q t0 (Q k) := fun h =>
        hk (Finset.mem_filter.2 ⟨Finset.mem_univ k, h⟩)
      have h2 := sm_bound Q hu.1 k
      rw [hu'] at h2
      exact le_antisymm (h2.trans (not_lt.1 h1)) (hu.1 k)

end OMAProof.S_arxiv_1903_01420_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_01420_c2.main := @OMAProof.S_arxiv_1903_01420_c2.final
