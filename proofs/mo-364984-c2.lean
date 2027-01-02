import OMAStatements.S_mo_364984_c2

open OMA.S_mo_364984_c2 Function
namespace Engel
variable {n : ℕ} {A : Mat n} {d x y : Vec n}

def mass (x : Vec n) : ℚ := ∑ i, (x i : ℚ)

lemma total (hc : ∀ j, ∑ i, A i j = 1) (x : Vec n) :
    ∑ i, lin A x i = mass x := by
  unfold lin mass
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hc, one_mul]

lemma monoLin (ha : ∀ i j, 0 ≤ A i j) (h : x ≤ y) (i : Fin n) :
    lin A x i ≤ lin A y i :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by exact_mod_cast h j) (ha i j)

lemma lower (hd : Pos d) (A : Mat n) (x : Vec n) (i : Fin n) :
    lin A x i ≤ (step A d x i : ℚ) := by
  unfold step
  rw [Nat.cast_mul, mul_comm]
  exact (div_le_iff₀ (by exact_mod_cast hd i : (0 : ℚ) < d i)).mp (Nat.le_ceil _)

lemma upper (hd : Pos d) (hy : ∀ i, d i ∣ y i)
    (h : ∀ i, lin A x i ≤ y i) : step A d x ≤ y := by
  intro i
  obtain ⟨b,hb⟩ := hy i
  have hi := h i
  rw [hb, Nat.cast_mul, mul_comm] at hi
  rw [hb]
  exact Nat.mul_le_mul_left _ (Nat.ceil_le.mpr ((div_le_iff₀
    (by exact_mod_cast hd i : (0 : ℚ) < d i)).mpr hi))

def scale (c : ℕ) (x : Vec n) : Vec n := fun i => c * x i

lemma scaled (c : ℕ) (h : ∀ i, lin A x i = y i) :
    ∀ i, lin A (scale c x) i = scale c y i := by
  intro i
  simp only [scale, Nat.cast_mul, ← h i, lin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma multi (hd : Pos d) : ∃ c : ℕ, 0 < c ∧ ∀ i, d i ∣ c := by
  exact ⟨∏ i, d i, Finset.prod_pos fun i _ => hd i,
    fun i => Finset.dvd_prod_of_mem d (Finset.mem_univ i)⟩

lemma repeatOrbit (f : Vec n → Vec n) (hb : ∀ t : ℕ, f^[t] x ≤ y) :
    ∃ k p : ℕ, 0 < p ∧ ∀ t : ℕ, f^[k+(t+p)] x = f^[k+t] x := by
  let := (Set.finite_Iic y).to_subtype
  obtain ⟨a,b,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun t : ℕ => (⟨f^[t] x,hb t⟩ : Set.Iic y))
  have eq : f^[a] x = f^[b] x := congrArg Subtype.val he
  obtain ⟨i,j,lt,e⟩ : ∃ i j : ℕ, i < j ∧ f^[i] x = f^[j] x := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨a,b,h,eq⟩
    · exact ⟨b,a,h,eq.symm⟩
  refine ⟨i,j-i,by omega,fun t => ?_⟩
  rw [show i+(t+(j-i)) = t+j by omega, add_comm i t, iterate_add_apply,
    iterate_add_apply f t i, e]

lemma necessary (hd : Pos d) (hw : Works A d) : Rigid A := by
  intro u hu he p hp per
  obtain ⟨c,hc,dv⟩ := multi hd
  have hs (t : ℕ) : step A d (scale c (u t)) = scale c (u (t+1)) := by
    have e := scaled c (he t)
    refine le_antisymm (upper hd (fun i => dvd_mul_of_dvd_left (dv i) _) (fun i => (e i).le)) ?_
    intro i
    have h := lower hd A (scale c (u t)) i
    rw [e i] at h
    exact_mod_cast h
  have it (t : ℕ) : (step A d)^[t] (scale c (u 0)) = scale c (u t) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [iterate_succ_apply', ih, hs]
  obtain ⟨k,_,fix⟩ := hw (scale c (u 0)) (fun i => Nat.mul_pos hc (hu 0 i))
  rw [it] at fix
  have stable (t : ℕ) (ht : k ≤ t) : scale c (u t) = scale c (u k) := by
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t _ ih => rw [← hs, ih, fix]
  have back (t m : ℕ) : u (t + m*p) = u t := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, ← add_assoc, per, ih]
  have big : k ≤ k*p := Nat.le_mul_of_pos_right k hp
  have eq := (stable (1+k*p) (by omega)).trans (stable (0+k*p) (by omega)).symm
  rw [back, back] at eq
  exact funext fun i => Nat.eq_of_mul_eq_mul_left hc (congrFun eq i)

lemma dominates (x : Vec n) (hy : Pos y) : x ≤ scale (∑ j, x j) y := by
  intro i
  exact (Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
    (Nat.le_mul_of_pos_right _ (hy i))

lemma positive (ha : ∀ i j, 0 ≤ A i j) (hd : Pos d) (hv : Sol A y)
    (hx : Pos x) : Pos (step A d x) := by
  intro i
  have h := monoLin ha (dominates y hx) i
  rw [hv.2 i] at h
  have lt : (0 : ℚ) < lin A (scale (∑ j, y j) x) i :=
    lt_of_lt_of_le (by exact_mod_cast hv.1 i) h
  have eq : lin A (scale (∑ j, y j) x) i = (↑(∑ j, y j) : ℚ) * lin A x i := by
    simp only [lin, scale, Nat.cast_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [eq] at lt
  have hh := lt_of_lt_of_le (pos_of_mul_pos_right lt (by positivity)) (lower hd A x i)
  exact_mod_cast hh

lemma sufficient (ha : ∀ i j, 0 ≤ A i j) (hc : ∀ j, ∑ i, A i j = 1)
    (hd : Pos d) (hv : Sol A y) (hr : Rigid A) : Works A d := by
  intro x hx
  obtain ⟨c,cp,dv⟩ := multi hd
  let b := scale c (scale (∑ j, x j) y)
  have eb := scaled c (scaled (∑ j, x j) hv.2)
  have bound (t : ℕ) : (step A d)^[t] x ≤ b := by
    induction t with
    | zero => exact (dominates x hv.1).trans fun i => Nat.le_mul_of_pos_left _ cp
    | succ t ih =>
      rw [iterate_succ_apply']
      exact upper hd (fun i => dvd_mul_of_dvd_left (dv i) _)
        (fun i => (monoLin ha ih i).trans (eb i).le)
  have pos (t : ℕ) : Pos ((step A d)^[t] x) := by
    induction t with
    | zero => exact hx
    | succ t ih => rw [iterate_succ_apply']; exact positive ha hd hv ih
  obtain ⟨k,p,hp,per⟩ := repeatOrbit _ bound
  let u := fun t : ℕ => (step A d)^[k+t] x
  have recu (t : ℕ) : u (t+1) = step A d (u t) := by
    unfold u
    rw [← add_assoc, iterate_succ_apply']
  have le (t : ℕ) (i : Fin n) : lin A (u t) i ≤ u (t+1) i := by
    rw [recu]; exact lower hd A _ _
  have inc : Monotone (fun t => mass (u t)) := by
    apply monotone_nat_of_le_succ
    intro t
    change mass (u t) ≤ mass (u (t+1))
    rw [← total hc (u t)]
    exact Finset.sum_le_sum fun i _ => le t i
  have ex (t : ℕ) (i : Fin n) : lin A (u t) i = u (t+1) i := by
    have eq : mass (u t) = mass (u (t+1)) := by
      refine le_antisymm (inc (Nat.le_succ t)) ?_
      have h : mass (u (t+1)) ≤ mass (u (t+p)) := inc (show t+1 ≤ t+p by omega)
      rwa [show u (t+p) = u t from per t] at h
    rw [← total hc (u t)] at eq
    exact (Finset.sum_eq_sum_iff_of_le (g := fun j => (u (t+1) j : ℚ))
      (fun j _ => le t j)).mp eq i (Finset.mem_univ i)
  have fix := hr u (fun t => pos _) ex p hp per
  refine ⟨k, ⟨pos k, ?_⟩, (recu 0).symm.trans fix⟩
  intro i
  have e := ex 0 i
  rw [fix] at e
  exact e

lemma diagonal (ha : ∀ i j, 0 ≤ A i j) (hc : ∀ j, ∑ i, A i j = 1)
    (hd : ∀ i, 0 < A i i) : Rigid A := by
  classical
  intro u _ he p hp per
  have existsVal (i : Fin n) : ∃ a, ∃ t, u t i = a := ⟨_,0,rfl⟩
  let m : Vec n := fun i => Nat.find (existsVal i)
  have low (t : ℕ) : m ≤ u t := fun i => Nat.find_min' (existsVal i) ⟨t,rfl⟩
  have att (i : Fin n) : ∃ t, u (t+p) i = m i := by
    obtain ⟨t,h⟩ := Nat.find_spec (existsVal i)
    exact ⟨t,by rw [per]; exact h⟩
  have back (i : Fin n) (t : ℕ) (h : u (t+1) i = m i) :
      lin A m i ≤ m i := by
    exact (monoLin ha (low t) i).trans (by rw [he, h])
  have le (i : Fin n) : lin A m i ≤ m i := by
    obtain ⟨t,h⟩ := att i
    rw [show t+p = (t+p-1)+1 by omega] at h
    exact back i _ h
  have fixed (i : Fin n) : lin A m i = m i :=
    (Finset.sum_eq_sum_iff_of_le (g := fun j => (m j : ℚ)) (fun j _ => le j)).mp
      (total hc m) i (Finset.mem_univ i)
  funext i
  have prev (t : ℕ) (h : u (t+1) i = m i) : u t i = m i := by
    by_contra ne
    have lt : lin A m i < lin A (u t) i := by
      apply Finset.sum_lt_sum
      · exact fun j _ => mul_le_mul_of_nonneg_left (by exact_mod_cast low t j) (ha i j)
      · exact ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left
          (by exact_mod_cast lt_of_le_of_ne (low t i) (Ne.symm ne)) (hd i)⟩
    rw [fixed, he, h] at lt
    exact lt_irrefl _ lt
  obtain ⟨t,h⟩ := att i
  have descend (r s : ℕ) (hs : u (s+r) i = m i) : u s i = m i := by
    induction r with
    | zero => exact hs
    | succ r ih => exact ih (prev (s+r) hs)
  rw [show t+p = 1+(t+p-1) by omega] at h
  have h1 := descend _ 1 h
  exact h1.trans (prev 0 h1).symm

lemma leastSol (ha : ∀ i j, 0 ≤ A i j) (hc : ∀ j, ∑ i, A i j = 1)
    (hv : Sol A y) : ∃ k : ℕ, let z := (step A 1)^[k] 1
      Sol A z ∧ ∀ w, Sol A w → z ≤ w := by
  have hd : Pos (1 : Vec n) := fun _ => Nat.zero_lt_one
  let u := fun t : ℕ => (step A 1)^[t] 1
  have recu (t : ℕ) : u (t+1) = step A 1 (u t) := iterate_succ_apply' _ _ _
  have bound (z : Vec n) (hz : Sol A z) (t : ℕ) : u t ≤ z := by
    induction t with
    | zero => exact fun i => hz.1 i
    | succ t ih =>
      rw [recu]
      exact upper hd (fun _ => one_dvd _) fun i => (monoLin ha ih i).trans (hz.2 i).le
  have inc : Monotone u := by
    apply monotone_nat_of_le_succ
    intro t
    induction t with
    | zero => exact fun i => positive ha hd hv hd i
    | succ t ih =>
      conv => lhs; rw [recu t]
      exact upper hd (fun _ => one_dvd _) fun i =>
        (monoLin ha ih i).trans (by rw [recu (t+1)]; exact lower hd A _ _)
  obtain ⟨k,p,hp,per⟩ := repeatOrbit (step A 1) (bound y hv)
  have e : u (k+p) = u k := by simpa [u] using per 0
  have fix : u (k+1) = u k := le_antisymm
    ((inc (show k+1 ≤ k+p by omega)).trans e.le) (inc (Nat.le_succ k))
  have le (i : Fin n) : lin A (u k) i ≤ u k i := by
    have h := lower hd A (u k) i
    rwa [← recu, fix] at h
  exact ⟨k, ⟨fun i => inc (Nat.zero_le k) i, fun i =>
    (Finset.sum_eq_sum_iff_of_le (g := fun j => (u k j : ℚ)) (fun j _ => le j)).mp
      (total hc _) i (Finset.mem_univ i)⟩, fun z hz => bound z hz k⟩
end Engel

open Engel
theorem OMA.solution : type_of% @OMA.S_mo_364984_c2.main := by
  intro n A d ha hc hd _
  refine ⟨⟨?_,?_⟩, diagonal ha hc, ?_⟩
  · intro hw
    obtain ⟨k,h,_⟩ := hw d hd
    exact ⟨⟨_,h⟩, necessary hd hw⟩
  · rintro ⟨⟨v,hv⟩,hr⟩
    exact sufficient ha hc hd hv hr
  · rintro ⟨v,hv⟩
    exact leastSol ha hc hv
