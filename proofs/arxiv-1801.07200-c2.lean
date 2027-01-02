import OMAStatements.S_arxiv_1801_07200_c2
import Mathlib

namespace C1801
open OMA.S_arxiv_1801_07200_c2
open Finset

def P {l : ℕ} (e : ℕ) (κ : Fin l → ℤ) (x y : Fin l → ℤ) : Prop := ∃ w ∈ affineWeyl e κ, w x = y

lemma P.trans {l e : ℕ} {κ x y z : Fin l → ℤ} (h : P e κ x y) (h' : P e κ y z) : P e κ x z := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨v, hv, rfl⟩ := h'
  exact ⟨v * w, mul_mem hv hw, rfl⟩

lemma P.refl {l e : ℕ} {κ : Fin l → ℤ} (x : Fin l → ℤ) : P e κ x x := ⟨1, one_mem _, rfl⟩

lemma refl_app {l : ℕ} (e : ℕ) (κ : Fin l → ℤ) {i j : Fin l} (h : i ≠ j) (m : ℤ) (x : Fin l → ℤ) (k : Fin l) :
    reflect e κ i j m x k = if k = i then x j + (κ i - κ j + m * e) else
      if k = j then x i - (κ i - κ j + m * e) else x k := by
  unfold reflect
  by_cases h1 : k = i
  · subst h1; simp [Pi.single_apply, h]; ring
  · by_cases h2 : k = j
    · subst h2; simp [Pi.single_apply, h1]
      ring
    · simp [Pi.single_apply, h1, h2]

lemma refl_inv {l : ℕ} (e : ℕ) (κ : Fin l → ℤ) {i j : Fin l} (h : i ≠ j) (m : ℤ) (x : Fin l → ℤ) :
    reflect e κ i j m (reflect e κ i j m x) = x := by
  funext k
  rw [refl_app e κ h, refl_app e κ h, refl_app e κ h, refl_app e κ h]
  by_cases h1 : k = i
  · subst h1; simp [h.symm]
  · by_cases h2 : k = j
    · subst h2; simp [h1]
    · simp [h1, h2]

lemma P_lt {l : ℕ} (e : ℕ) (κ : Fin l → ℤ) {i j : Fin l} (h : i < j) (m : ℤ) (x : Fin l → ℤ) :
    P e κ x (reflect e κ i j m x) :=
  ⟨⟨_, _, refl_inv e κ h.ne m, refl_inv e κ h.ne m⟩, Subgroup.subset_closure ⟨i, j, h, m, fun _ => rfl⟩, rfl⟩

lemma refl_symm {l : ℕ} (e : ℕ) (κ : Fin l → ℤ) {i j : Fin l} (h : i ≠ j) (m : ℤ) (x : Fin l → ℤ) :
    reflect e κ i j m x = reflect e κ j i (-m) x := by
  funext k
  rw [refl_app e κ h, refl_app e κ h.symm]
  by_cases h1 : k = i
  · subst h1; simp [h]; ring
  · by_cases h2 : k = j
    · subst h2; simp [h1]; ring
    · simp [h1, h2]

lemma P_ne {l : ℕ} (e : ℕ) (κ : Fin l → ℤ) {i j : Fin l} (h : i ≠ j) (m : ℤ) (x : Fin l → ℤ) :
    P e κ x (reflect e κ i j m x) := by
  rcases lt_or_gt_of_ne h with h' | h'
  · exact P_lt e κ h' m x
  · rw [refl_symm e κ h]; exact P_lt e κ h' _ x

/-- permutations -/
lemma P_perm {l : ℕ} (e : ℕ) (κ : Fin l → ℤ) (σ : Equiv.Perm (Fin l)) :
    ∀ x : Fin l → ℤ, P e κ x (fun k => x (σ k) - κ (σ k) + κ k) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro x; simpa using P.refl x
  | swap_mul σ i j hij ih =>
    intro x
    have h := (P_ne e κ hij 0 x).trans (ih _)
    convert h using 1
    funext k
    rw [refl_app e κ hij]
    simp only [Equiv.Perm.mul_apply]
    by_cases h1 : σ k = i
    · simp [h1]; ring
    · by_cases h2 : σ k = j
      · simp [h2, hij.symm]; ring
      · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne]

lemma P_trans2 {l : ℕ} (e : ℕ) (κ : Fin l → ℤ) {i j : Fin l} (h : i ≠ j) (m : ℤ) (x : Fin l → ℤ) :
    P e κ x (x + (m * e) • (Pi.single i (1 : ℤ) - Pi.single j 1)) := by
  have h' := (P_ne e κ h 0 x).trans (P_ne e κ h m _)
  convert h' using 1
  funext k
  rw [refl_app e κ h, refl_app e κ h, refl_app e κ h, refl_app e κ h]
  by_cases h1 : k = i
  · subst h1; simp [Pi.single_apply, h, h.symm]; ring
  · by_cases h2 : k = j
    · subst h2; simp [Pi.single_apply, h1]; ring
    · simp [Pi.single_apply, h1, h2]

lemma P_vec {l : ℕ} (e : ℕ) (κ : Fin l → ℤ) (o : Fin l) (v : Fin l → ℤ) (S : Finset (Fin l)) (x : Fin l → ℤ) :
    P e κ x (x + ∑ i ∈ S, (v i * e) • (Pi.single i (1 : ℤ) - Pi.single o 1)) := by
  induction S using Finset.induction_on with
  | empty => simpa using P.refl x
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, add_comm (_ • _), ← add_assoc]
    refine ih.trans ?_
    by_cases h : i = o
    · subst h; simpa using P.refl _
    · exact P_trans2 e κ h _ _

lemma P_shift {l : ℕ} (e : ℕ) (κ : Fin l → ℤ) (v x : Fin l → ℤ) (hv : ∑ i, v i = 0) :
    P e κ x (fun k => x k + v k * e) := by
  rcases Nat.eq_zero_or_pos l with h | h
  · subst h; convert P.refl x
  · convert P_vec e κ ⟨0, h⟩ v univ x using 1
    funext k
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hv]
    simp [Pi.single_apply]

def N {l : ℕ} (e : ℕ) (κ x : Fin l → ℤ) (c : ZMod e) : ℤ :=
  ∑ i, if ((κ i - x i : ℤ) : ZMod e) = c then 1 else 0

lemma refl_eq_comp {l : ℕ} (e : ℕ) (κ : Fin l → ℤ) {i j : Fin l} (h : i ≠ j) (m : ℤ) (x : Fin l → ℤ) (k : Fin l) :
    ((κ k - reflect e κ i j m x k : ℤ) : ZMod e) = ((κ (Equiv.swap i j k) - x (Equiv.swap i j k) : ℤ) : ZMod e) := by
  rw [refl_app e κ h]
  by_cases h1 : k = i
  · subst h1; simp; ring
  · by_cases h2 : k = j
    · subst h2; simp [h1]; ring
    · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne]

lemma N_inv {l : ℕ} (e : ℕ) (κ : Fin l → ℤ) (w : Equiv.Perm (Fin l → ℤ)) (hw : w ∈ affineWeyl e κ) :
    ∀ x c, N e κ (w x) c = N e κ x c := by
  unfold affineWeyl at hw
  induction hw using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨i, j, hij, m, h⟩ := hw
    intro x c
    unfold N
    rw [← Equiv.sum_comp (Equiv.swap i j) (fun i => if ((κ i - x i : ℤ) : ZMod e) = c then (1:ℤ) else 0)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h, refl_eq_comp e κ hij.ne]
  | one => intros; rfl
  | mul a b _ _ ha hb => intro x c; rw [Equiv.Perm.mul_apply, ha, hb]
  | inv a _ ha => intro x c; rw [← ha, ← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl

lemma content_cast {l : ℕ} (e : ℕ) (κ : Fin l → ℤ) (a : Fin l → ℕ) (c : ZMod e) :
    (content e κ a c : ℤ) = ∑ i, ∑ r ∈ range (a i), if ((κ i - r : ℤ) : ZMod e) = c then 1 else 0 := by
  unfold content residue
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_filter]; push_cast; rfl

lemma content_diff {l : ℕ} (e : ℕ) (κ : Fin l → ℤ) (a : Fin l → ℕ) (c : ZMod e) :
    (content e κ a c : ℤ) - content e κ a (c + 1) =
      (∑ i, if ((κ i : ℤ) : ZMod e) = c then 1 else 0) - N e κ (point a) c := by
  rw [content_cast, content_cast, N, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  have := Finset.sum_range_sub' (fun r : ℕ => if ((κ i - r : ℤ) : ZMod e) = c then (1:ℤ) else 0) (a i)
  rw [Nat.cast_zero, sub_zero] at this
  refine Eq.trans ?_ this
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  refine if_congr ?_ rfl rfl
  push_cast
  constructor <;> intro h
  · linear_combination h
  · linear_combination h

lemma content_sum {l : ℕ} (e : ℕ) [NeZero e] (κ : Fin l → ℤ) (a : Fin l → ℕ) :
    ∑ c, (content e κ a c : ℤ) = ∑ i, (a i : ℤ) := by
  simp_rw [content_cast]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp

lemma const_of {e : ℕ} [NeZero e] (d : ZMod e → ℤ) (h : ∀ c, d c = d (c + 1)) (c : ZMod e) : d c = d 0 := by
  have : ∀ k : ℕ, d (k : ZMod e) = d 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [← ih, h k]; push_cast; rfl
  simpa using this c.val

lemma content_iff {l : ℕ} (e : ℕ) [NeZero e] (κ : Fin l → ℤ) (a b : Fin l → ℕ) (hs : ∑ i, a i = ∑ i, b i) :
    (∀ c, content e κ a c = content e κ b c) ↔ ∀ c, N e κ (point a) c = N e κ (point b) c := by
  constructor
  · intro h c
    have h1 := content_diff e κ a c
    have h2 := content_diff e κ b c
    rw [h, h] at h1
    linarith
  · intro h
    have hc := const_of (fun c => (content e κ a c : ℤ) - content e κ b c) (fun c => by
      have h1 := content_diff e κ a c
      have h2 := content_diff e κ b c
      rw [h] at h1
      linarith)
    have h3 : ∑ c, ((content e κ a c : ℤ) - content e κ b c) = 0 := by
      rw [Finset.sum_sub_distrib, content_sum, content_sum]
      have : (∑ i, (a i : ℤ)) = ∑ i, (b i : ℤ) := by exact_mod_cast hs
      rw [this, sub_self]
    rw [Finset.sum_congr rfl (fun c _ => hc c)] at h3
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_eq_zero,
      Nat.cast_eq_zero, NeZero.ne e, false_or] at h3
    intro c
    have := hc c
    rw [h3] at this
    omega

lemma exists_perm {α β : Type*} [Fintype α] [DecidableEq β] [DecidableEq α] (f g : α → β)
    (h : ∀ c, (univ.filter fun i => f i = c).card = (univ.filter fun i => g i = c).card) :
    ∃ σ : Equiv.Perm α, ∀ i, g (σ i) = f i := by
  have E : ∀ c, Nonempty ({i // f i = c} ≃ {i // g i = c}) := fun c => by
    rw [← Fintype.card_eq, Fintype.card_subtype, Fintype.card_subtype]; exact h c
  have E'' : ∀ c, {i // f i = c} ≃ {i // g i = c} := fun c => Classical.choice (E c)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight E'').trans (Equiv.sigmaFiberEquiv g)), fun i => ?_⟩
  exact (E'' (f i) ⟨i, rfl⟩).2

lemma orbit_iff {l : ℕ} (e : ℕ) [NeZero e] (κ : Fin l → ℤ) (a b : Fin l → ℕ) (hs : ∑ i, a i = ∑ i, b i) :
    (∃ w ∈ affineWeyl e κ, w (point a) = point b) ↔ ∀ c, content e κ a c = content e κ b c := by
  rw [content_iff e κ a b hs]
  constructor
  · rintro ⟨w, hw, h⟩ c
    rw [← h, N_inv e κ w hw]
  · intro h
    obtain ⟨σ, hσ⟩ := exists_perm (fun i => ((κ i - point b i : ℤ) : ZMod e))
      (fun i => ((κ i - point a i : ℤ) : ZMod e)) (fun c => by
        have := h c
        unfold N at this
        rw [Finset.sum_boole, Finset.sum_boole] at this
        exact_mod_cast this.symm)
    have hd : ∀ i, ∃ v : ℤ, point b i = point a (σ i) - κ (σ i) + κ i + v * e := by
      intro i
      have h1 := hσ i
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
      obtain ⟨v, hv⟩ := h1
      exact ⟨-v, by linear_combination -hv⟩
    choose v hv using hd
    have hv0 : ∑ i, v i = 0 := by
      have h1 : ∑ i, point b i = ∑ i, (point a (σ i) - κ (σ i) + κ i + v i * e) :=
        Finset.sum_congr rfl fun i _ => hv i
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Equiv.sum_comp σ (point a), Equiv.sum_comp σ κ, ← Finset.sum_mul] at h1
      have h2 : ∑ i, point b i = ∑ i, point a i := by
        unfold point; exact_mod_cast hs.symm
      have h3 : (∑ i, v i) * (e : ℤ) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h
      · exact h
      · exact absurd h (by exact_mod_cast NeZero.ne e)
    have := (P_perm e κ σ (point a)).trans (P_shift e κ v _ hv0)
    obtain ⟨w, hw, hh⟩ := this
    exact ⟨w, hw, by rw [hh]; funext i; rw [hv]⟩

lemma shape_sum {l n : ℕ} (t : Fin n → Fin l) : ∑ i, shape t i = n := by
  unfold shape
  have := Finset.card_eq_sum_card_fiberwise (f := t) (s := univ) (t := univ) (fun _ _ => by simp)
  simpa using this.symm

lemma shape_succ {l n : ℕ} (t : Fin (n + 1) → Fin l) (i : Fin l) :
    shape t i = shape (fun k : Fin n => t k.castSucc) i + if t (Fin.last n) = i then 1 else 0 := by
  unfold shape
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]

lemma seq_castSucc {l n : ℕ} (e : ℕ) (κ : Fin l → ℤ) (t : Fin (n + 1) → Fin l) (k : Fin n) :
    residueSeq e κ t k.castSucc = residueSeq e κ (fun k : Fin n => t k.castSucc) k := by
  unfold residueSeq
  congr 1
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp [(Fin.castSucc_lt_last k).not_gt]

lemma seq_last {l n : ℕ} (e : ℕ) (κ : Fin l → ℤ) (t : Fin (n + 1) → Fin l) :
    residueSeq e κ t (Fin.last n) =
      residue e κ (t (Fin.last n)) (shape (fun k : Fin n => t k.castSucc) (t (Fin.last n))) := by
  unfold residueSeq shape
  congr 1
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp [Fin.castSucc_lt_last]

lemma content_shape {l : ℕ} (e : ℕ) (κ : Fin l → ℤ) (c : ZMod e) : ∀ {n : ℕ} (t : Fin n → Fin l),
    content e κ (shape t) c = ∑ k, if residueSeq e κ t k = c then 1 else 0
  | 0, t => by simp [content, shape]
  | n + 1, t => by
    rw [Fin.sum_univ_castSucc, seq_last]
    simp_rw [seq_castSucc]
    rw [← content_shape e κ c (fun k : Fin n => t k.castSucc)]
    unfold content
    simp_rw [shape_succ]
    rw [← Finset.add_sum_erase _ _ (mem_univ (t (Fin.last n))),
      ← Finset.add_sum_erase (a := t (Fin.last n)) univ (fun i => #{r ∈ range (shape (fun k : Fin n => t k.castSucc) i) | residue e κ i r = c}) (mem_univ _)]
    have h1 : ∀ i ∈ univ.erase (t (Fin.last n)),
        #{r ∈ range (shape (fun k : Fin n => t k.castSucc) i + if t (Fin.last n) = i then 1 else 0) | residue e κ i r = c}
          = #{r ∈ range (shape (fun k : Fin n => t k.castSucc) i) | residue e κ i r = c} := by
      intro i hi
      rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hi)), add_zero]
    rw [Finset.sum_congr rfl h1, if_pos rfl, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]; ring
    · ring

end C1801

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_07200_c2.main := by
  intro l e he κ
  have : NeZero e := ⟨by omega⟩
  refine ⟨fun a b h => C1801.orbit_iff e κ a b h, fun n s t h => ?_⟩
  rw [C1801.orbit_iff e κ _ _ (by rw [C1801.shape_sum, C1801.shape_sum])]
  intro c
  rw [C1801.content_shape, C1801.content_shape, h]
