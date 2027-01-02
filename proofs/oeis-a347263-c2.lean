import OMAStatements.S_oeis_a347263_c2
import Mathlib

-- Upstream: lefttosolve statements/oeis-a347263-c2.lean (declaration OMA.S_oeis_a347263_c2.main)

-- Credit: @TataSatyaPratheek
-- Proof. A positive height at label j equals (n - j(j+1)/2)/j + 1, and positive heights strictly
-- decrease as j grows. In the sweep defining `cuts` every even label is paired with a smaller
-- odd label that has a positive height, so each stored cut is smaller than the height of its odd
-- label (an invariant of the fold). Hence `entry n k` is positive exactly when the height at
-- j = 2k - 1 is, i.e. when (2k - 1) ∣ n and k(2k - 1) ≤ n (the characterisation noted in the
-- comments on review issue #258968). Consecutive positive entries of column k are then 2k - 1
-- rows apart, and k ↦ (2k - 1, n/(2k - 1) - k) is a bijection onto the pairs counted by
-- `representations n` (whose divisor component is forced to be odd).

namespace W73a347263

open OMA.S_oeis_a347263_c2

theorem two_mul_triangle (j : ℕ) : 2 * triangle j = j * (j + 1) := by
  unfold triangle
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd

theorem triangle_odd (k : ℕ) : triangle (2 * k - 1) = (2 * k - 1) * k := by
  rcases k with _ | k
  · simp [triangle]
  · rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    have h := two_mul_triangle (2 * k + 1)
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by norm_num)
    rw [h]
    ring

theorem height_ne_zero {n j : ℕ} (h : height n j ≠ 0) :
    0 < j ∧ triangle j ≤ n ∧ height n j = (n - triangle j) / j + 1 := by
  unfold height at h ⊢
  split_ifs at h ⊢ with hc
  · exact ⟨hc.1, hc.2.1, rfl⟩
  · exact absurd rfl h

theorem height_lt {n o j : ℕ} (hoj : o < j) (ho : height n o ≠ 0) (hj : height n j ≠ 0) :
    height n j < height n o := by
  obtain ⟨ho0, hoT, hoh⟩ := height_ne_zero ho
  obtain ⟨hj0, hjT, hjh⟩ := height_ne_zero hj
  rw [hoh, hjh]
  have htri : triangle o + j ≤ triangle j := by
    have h1 := two_mul_triangle o
    have h2 := two_mul_triangle j
    obtain ⟨t, rfl⟩ : ∃ t, j = o + 1 + t := ⟨j - o - 1, by omega⟩
    nlinarith
  have hB : n - triangle j + j ≤ n - triangle o := by omega
  have h1 : (n - triangle j + j) / j = (n - triangle j) / j + 1 := Nat.add_div_right _ hj0
  have h2 : (n - triangle j + j) / j ≤ (n - triangle o) / j := Nat.div_le_div_right hB
  have h3 : (n - triangle o) / j ≤ (n - triangle o) / o := Nat.div_le_div_left hoj.le ho0
  omega

theorem height_odd_ne_zero_iff {n k : ℕ} (hk : 0 < k) :
    height n (2 * k - 1) ≠ 0 ↔ (2 * k - 1) ∣ n ∧ (2 * k - 1) * k ≤ n := by
  unfold height
  rw [triangle_odd]
  constructor
  · intro h
    split_ifs at h with hc
    · obtain ⟨-, hle, hmod⟩ := hc
      refine ⟨?_, hle⟩
      have h1 : (2 * k - 1) ∣ n - (2 * k - 1) * k := Nat.dvd_of_mod_eq_zero hmod
      have h2 : (2 * k - 1) ∣ (n - (2 * k - 1) * k) + (2 * k - 1) * k :=
        dvd_add h1 (dvd_mul_right _ _)
      rwa [Nat.sub_add_cancel hle] at h2
    · exact absurd rfl h
  · rintro ⟨hd, hle⟩
    rw [if_pos ⟨by omega, hle, Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hd (dvd_mul_right _ _))⟩]
    exact Nat.succ_ne_zero _

/-- The step of the fold in `cuts`. -/
def F (n : ℕ) : List ℕ × List (ℕ × ℕ) → ℕ → List ℕ × List (ℕ × ℕ) := fun state i =>
    let j := i + 1
    if height n j = 0 then state
    else if j % 2 = 1 then (j :: state.1, state.2)
    else match state.1 with
      | [] => state
      | o :: rest => (rest, (o, height n j) :: state.2)

theorem cuts_eq (n : ℕ) : cuts n = ((List.range n).foldl (F n) ([], [])).2 := rfl

/-- Invariant of the fold after the labels `1, ..., m`. -/
def Inv (n m : ℕ) (s : List ℕ × List (ℕ × ℕ)) : Prop :=
  (∀ o ∈ s.1, o ≤ m ∧ height n o ≠ 0) ∧ (∀ p ∈ s.2, p.2 < height n p.1)

theorem F_inv (n m : ℕ) (s : List ℕ × List (ℕ × ℕ)) (h : Inv n m s) :
    Inv n (m + 1) (F n s m) := by
  obtain ⟨st, ps⟩ := s
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  have h1' : ∀ o ∈ st, o ≤ m + 1 ∧ height n o ≠ 0 :=
    fun o ho => ⟨(h1 o ho).1.trans (Nat.le_succ m), (h1 o ho).2⟩
  unfold F
  by_cases hz : height n (m + 1) = 0
  · simp only [hz, ↓reduceIte]
    exact ⟨h1', h2⟩
  · simp only [hz, ↓reduceIte]
    by_cases hodd : (m + 1) % 2 = 1
    · simp only [hodd, ↓reduceIte]
      refine ⟨?_, h2⟩
      intro o ho
      rcases List.mem_cons.1 ho with rfl | ho
      · exact ⟨le_rfl, hz⟩
      · exact h1' o ho
    · simp only [hodd, ↓reduceIte]
      cases st with
      | nil => exact ⟨h1', h2⟩
      | cons o rest =>
        refine ⟨fun o' ho' => h1' o' (List.mem_cons_of_mem _ ho'), ?_⟩
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · have ho := h1 o (by simp)
          exact height_lt (Nat.lt_succ_of_le ho.1) ho.2 hz
        · exact h2 p hp

theorem fold_inv (n m : ℕ) : Inv n m ((List.range m).foldl (F n) ([], [])) := by
  induction m with
  | zero => simp [Inv]
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact F_inv n m _ ih

theorem cuts_lt (n : ℕ) : ∀ p ∈ cuts n, p.2 < height n p.1 := by
  rw [cuts_eq]
  exact (fold_inv n n).2

theorem lookup_mem {l : List (ℕ × ℕ)} {a b : ℕ} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨x, y⟩ := p
    by_cases hx : a = x
    · subst hx
      simp [List.lookup] at h
      subst h
      simp
    · have hbe : (a == x) = false := by simpa using hx
      have : l.lookup a = some b := by simpa only [List.lookup, hbe] using h
      exact List.mem_cons_of_mem _ (ih this)

theorem polygonal_pos {j t : ℕ} (ht : 0 < t) : 0 < polygonal j t := by
  unfold polygonal
  exact Nat.lt_of_lt_of_le ht (Nat.le_add_right _ _)

theorem entry_pos_iff {n k : ℕ} : 0 < entry n k ↔ height n (2 * k - 1) ≠ 0 := by
  have hinv := cuts_lt n
  unfold entry
  simp only
  cases h : (cuts n).lookup (2 * k - 1) with
  | none =>
    simp only
    constructor
    · intro hpos hz
      rw [hz] at hpos
      simp [polygonal] at hpos
    · intro hz
      exact Nat.lt_of_lt_of_le (polygonal_pos (Nat.pos_of_ne_zero hz)) (Nat.le_add_right _ _)
  | some r =>
    simp only
    have hr := hinv _ (lookup_mem h)
    simp only at hr
    constructor
    · intro _
      omega
    · intro _
      have := polygonal_pos (j := 2 * k - 1) (Nat.sub_pos_of_lt hr)
      omega

theorem entry_pos {n k : ℕ} (hk : 0 < k) :
    0 < entry n k ↔ (2 * k - 1) ∣ n ∧ (2 * k - 1) * k ≤ n :=
  entry_pos_iff.trans (height_odd_ne_zero_iff hk)

theorem rep_odd {n d b : ℕ} (hd : 1 ≤ d) (hdn : d ∣ n) (h : d * b + triangle d = n) :
    ∃ e, d = 2 * e + 1 := by
  obtain ⟨e, he | he⟩ := Nat.even_or_odd' d
  · exfalso
    have he0 : 0 < e := by omega
    have hT : triangle d = e * (2 * e + 1) := by
      have h2 := two_mul_triangle d
      rw [he] at h2 ⊢
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by norm_num)
      rw [h2]
      ring
    have hdT : d ∣ triangle d := by
      have : triangle d = n - d * b := by omega
      rw [this]
      exact Nat.dvd_sub hdn (dvd_mul_right _ _)
    rw [hT, he, show 2 * e = e * 2 by ring] at hdT
    have := Nat.dvd_of_mul_dvd_mul_left he0 hdT
    omega
  · exact ⟨e, he⟩

theorem triangle_odd' (e : ℕ) : triangle (2 * e + 1) = (2 * e + 1) * (e + 1) := by
  have := triangle_odd (e + 1)
  rwa [show 2 * (e + 1) - 1 = 2 * e + 1 by omega] at this

end W73a347263

open W73a347263 OMA.S_oeis_a347263_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a347263_c2.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    unfold representations
    have hfilt : (Finset.Icc 1 n).filter (fun k => 0 < entry n k) =
        (Finset.Icc 1 n).filter (fun k => (2 * k - 1) ∣ n ∧ (2 * k - 1) * k ≤ n) := by
      apply Finset.filter_congr
      intro k hk
      rw [Finset.mem_Icc] at hk
      exact entry_pos (by omega)
    rw [hfilt]
    refine Finset.card_nbij' (fun k => (2 * k - 1, n / (2 * k - 1) - k)) (fun p => (p.1 + 1) / 2)
      ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨hk1, hkn⟩, ⟨a, ha⟩, hle⟩ := hk
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      dsimp only
      have hd0 : 0 < 2 * k - 1 := by omega
      have hdiv : n / (2 * k - 1) = a := by
        rw [ha]
        exact Nat.mul_div_cancel_left a hd0
      rw [hdiv]
      have hka : k ≤ a := by
        rw [ha] at hle
        exact Nat.le_of_mul_le_mul_left hle hd0
      have hd_le : 2 * k - 1 ≤ n := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hle
      have ha_le : a ≤ n := by
        rw [ha]
        exact Nat.le_mul_of_pos_left a hd0
      refine ⟨⟨⟨by omega, hd_le⟩, by omega⟩, ⟨a, ha⟩, ?_⟩
      rw [triangle_odd, ← Nat.mul_add, Nat.sub_add_cancel hka, ha]
    · rintro ⟨d, b⟩ hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_range] at hp
      obtain ⟨⟨⟨hd1, hdn⟩, hbn⟩, hdvd, heq⟩ := hp
      dsimp only at hd1 hdn hbn hdvd heq
      obtain ⟨e, rfl⟩ := rep_odd hd1 hdvd heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      dsimp only
      rw [show (2 * e + 1 + 1) / 2 = e + 1 by omega, show 2 * (e + 1) - 1 = 2 * e + 1 by omega]
      rw [triangle_odd'] at heq
      have : e + 1 ≤ (2 * e + 1) * (e + 1) := Nat.le_mul_of_pos_left _ (by omega)
      exact ⟨⟨by omega, by omega⟩, hdvd, by omega⟩
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
      dsimp only
      omega
    · rintro ⟨d, b⟩ hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_range] at hp
      obtain ⟨⟨⟨hd1, hdn⟩, hbn⟩, hdvd, heq⟩ := hp
      dsimp only at hd1 hdn hbn hdvd heq
      obtain ⟨e, rfl⟩ := rep_odd hd1 hdvd heq
      dsimp only
      rw [show (2 * e + 1 + 1) / 2 = e + 1 by omega, show 2 * (e + 1) - 1 = 2 * e + 1 by omega]
      rw [triangle_odd'] at heq
      have : n / (2 * e + 1) = b + (e + 1) := by
        rw [← heq, ← Nat.mul_add]
        exact Nat.mul_div_cancel_left _ (by omega)
      rw [this]
      simp
  · intro k n m hk hn hnm hpn hpm hz
    rw [entry_pos hk] at hpn hpm
    obtain ⟨⟨a, ha⟩, hn1⟩ := hpn
    obtain ⟨⟨b, hb⟩, hm1⟩ := hpm
    have hj0 : 0 < 2 * k - 1 := by omega
    have hab : a < b := by
      by_contra h
      push_neg at h
      have := Nat.mul_le_mul_left (2 * k - 1) h
      omega
    have e1 : (2 * k - 1) * (a + 1) = (2 * k - 1) * a + (2 * k - 1) := by ring
    by_cases hb' : b = a + 1
    · subst hb'
      omega
    · exfalso
      have e2 : (2 * k - 1) * (a + 2) ≤ (2 * k - 1) * b := Nat.mul_le_mul_left _ (by omega)
      have e3 : (2 * k - 1) * (a + 2) = (2 * k - 1) * a + 2 * (2 * k - 1) := by ring
      have hmid := hz ((2 * k - 1) * (a + 1)) (by omega) (by omega)
      have hpos : 0 < entry ((2 * k - 1) * (a + 1)) k := by
        rw [entry_pos hk]
        refine ⟨⟨a + 1, rfl⟩, ?_⟩
        omega
      omega
