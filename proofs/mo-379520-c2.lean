import OMAStatements.S_mo_379520_c2

open OMA.S_mo_379520_c2 Finset
namespace CFour
variable {n : ℕ} {G : Graph n} {S : Finset (Fin n)} {L R : Fin n → Finset (Fin n)}

lemma collision (hl : ∀ b, L b ⊆ G.nbr b) (hr : ∀ b, R b ⊆ G.nbr b)
    (h : ¬ C4 G) : Set.InjOn (ends (n := n)) ↑(paths S L R) := by
  rintro ⟨b,a,c⟩ hb ⟨d,x,y⟩ hd he
  change (a,c) = (x,y) at he
  cases he
  simp only [mem_coe, paths, mem_sigma, mem_erase] at hb hd
  have ab := hl b hb.2.1
  have cb := hr b hb.2.2.2
  have ad := hl d hd.2.1
  have cd := hr d hd.2.2.2
  have ne : ∀ {i j}, i ∈ G.nbr j → i ≠ j := by
    rintro i j hij rfl
    exact G.loopless _ hij
  by_cases e : b = d
  · subst d
    rfl
  exact (h ⟨a,b,c,d,ne ab,hb.2.2.1.symm,ne ad,(ne cb).symm,e,ne cd,ab,cb,cd,ad⟩).elim

lemma weighted (h : ¬ C4 G) (hl : ∀ b, L b ⊆ G.nbr b)
    (inside : ∀ b, L b ⊆ S) (w : Fin n → ℕ)
    (mono : ∀ b, ∀ a ∈ L b, w b ≤ w a) :
    (∑ b ∈ S, (L b).card * ((L b).card - 1) * w b ^ 2) ≤ (∑ a ∈ S, w a) ^ 2 := by
  let P := paths S L L
  let f := fun q : Fin n × Fin n => w q.1 * w q.2
  have sub : P.image ends ⊆ S ×ˢ S := by
    intro q hq
    obtain ⟨⟨b,a,c⟩,hp,rfl⟩ := mem_image.mp hq
    simp only [P, paths, mem_sigma, mem_erase] at hp
    exact mem_product.mpr ⟨inside b hp.2.1, inside b hp.2.2.2⟩
  calc
    _ = ∑ p ∈ P, w p.1 ^ 2 := by
      unfold P paths
      rw [sum_sigma]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_sigma, mul_assoc, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun a ha => ?_
      simp [card_erase_of_mem ha]
    _ ≤ ∑ p ∈ P, f (ends p) := by
      refine sum_le_sum ?_
      rintro ⟨b,a,c⟩ hp
      simp only [P, paths, mem_sigma, mem_erase] at hp
      rw [sq]
      exact Nat.mul_le_mul (mono b a hp.2.1) (mono b c hp.2.2.2)
    _ = ∑ q ∈ P.image ends, f q := (sum_image (collision hl hl h)).symm
    _ ≤ ∑ q ∈ S ×ˢ S, f q := sum_le_sum_of_subset sub
    _ = _ := by rw [sum_product, sq, sum_mul]; simp [f, mul_sum]

lemma inside (G : Graph n) (b : Fin n) : G.nbr b ⊆ G.active :=
  fun a ha => (G.index_ok a).mpr ⟨b, G.symm ha⟩

lemma dense (h : ¬ C4 G) : G.M ^ 2 ≤ n * (G.M + n ^ 2) := by
  have hw := weighted h (L := G.nbr) (fun _ => Subset.rfl) (inside G)
    (fun _ => 1) (by intros; exact le_rfl)
  simp only [one_pow, mul_one, sum_const, smul_eq_mul] at hw
  have hn : G.active.card ≤ n := by simpa using card_le_univ G.active
  have cs := sum_mul_sq_le_sq_mul_sq G.active (fun _ => 1) (fun b => (G.nbr b).card)
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, ← G.size_ok] at cs
  refine cs.trans (Nat.mul_le_mul hn ?_)
  calc
    _ = ∑ b ∈ G.active, ((G.nbr b).card + (G.nbr b).card * ((G.nbr b).card - 1)) := by
      refine sum_congr rfl fun b _ => ?_
      generalize (G.nbr b).card = d
      cases d <;> simp
      ring
    _ ≤ _ := by
      rw [sum_add_distrib, ← G.size_ok]
      exact Nat.add_le_add_left (hw.trans (Nat.pow_le_pow_left hn 2)) _

lemma upper_sub (G : Graph n) (b : Fin n) : upper G b ⊆ G.nbr b :=
  filter_subset _ _

lemma row (d u t : ℕ) (hu : u ≤ d) :
    t ^ 2 * (u * d) ≤ t ^ 3 * d + u * (u - 1) * d ^ 2 := by
  by_cases e : u ≤ t
  · exact le_add_right (by nlinarith [Nat.mul_le_mul_left (t^2*d) e])
  have ht : t ^ 2 ≤ (u - 1) * d := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  calc
    _ ≤ (u - 1) * d * (u * d) := Nat.mul_le_mul_right _ ht
    _ = u * (u - 1) * d ^ 2 := by ring
    _ ≤ _ := Nat.le_add_left _ _

lemma sparse (h : ¬ C4 G) : scans G ^ 3 ≤ 64 * (G.M + 1) ^ 4 := by
  have hw := weighted h (upper_sub G) (fun b => (upper_sub G b).trans (inside G b))
    (fun b => (G.nbr b).card) (fun _ _ ha => (mem_filter.mp ha).2)
  rw [← G.size_ok] at hw
  let r := Nat.nthRoot 3 G.M
  let t := r + 1
  have ht : G.M ≤ t ^ 3 := (Nat.lt_pow_nthRoot_add_one (by decide : 3 ≠ 0) G.M).le
  have hr : r ^ 3 ≤ G.M := Nat.pow_nthRoot_le (Or.inl (by decide))
  have ht' : t ^ 3 ≤ 8 * (G.M + 1) := by
    by_cases e : r = 0
    · simp [t, e]; omega
    calc
      _ ≤ (2*r)^3 := Nat.pow_le_pow_left (by unfold t; omega) _
      _ = 8*r^3 := by ring
      _ ≤ _ := by omega
  have bound : scans G ≤ 2*t*G.M := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t^2 by unfold t; positivity)
    calc
      _ ≤ ∑ b ∈ G.active, (t^3 * (G.nbr b).card +
          (upper G b).card * ((upper G b).card - 1) * (G.nbr b).card ^ 2) := by
        rw [scans, mul_sum]
        exact sum_le_sum fun b _ => row _ _ _ (card_le_card (upper_sub G b))
      _ ≤ t^3 * G.M + G.M^2 := by
        rw [sum_add_distrib, ← mul_sum, ← G.size_ok]
        exact Nat.add_le_add_left hw _
      _ ≤ t^3 * G.M + t^3 * G.M := by
        rw [sq]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _
      _ = _ := by ring
  calc
    _ ≤ (2*t*G.M)^3 := Nat.pow_le_pow_left bound _
    _ = 8*t^3*G.M^3 := by ring
    _ ≤ 8*(8*(G.M+1))*(G.M+1)^3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ ht') (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring

lemma detect :
    let P := paths G.active (upper G) G.nbr
    (P.image ends).card < P.card ↔ C4 G := by
  intro P
  constructor
  · intro hs
    by_contra h
    exact hs.ne (card_image_iff.mpr (collision (upper_sub G) (fun _ => Subset.rfl) h))
  intro hc
  apply lt_of_le_of_ne card_image_le
  intro he
  have inj := card_image_iff.mp he
  have test : ∀ a b c d : Fin n, a ≠ c → b ≠ d →
      a ∈ G.nbr b → c ∈ G.nbr b → c ∈ G.nbr d → a ∈ G.nbr d →
      (G.nbr b).card ≤ (G.nbr a).card → (G.nbr d).card ≤ (G.nbr a).card → False := by
    intro a b c d ac bd ab cb cd ad hb hd
    have aux : ∀ i, a ∈ G.nbr i → c ∈ G.nbr i →
        (G.nbr i).card ≤ (G.nbr a).card → (⟨i,a,c⟩ : Path2 n) ∈ P := by
      intro i ai ci hi
      exact mem_sigma.mpr ⟨(G.index_ok i).mpr ⟨a,ai⟩, mem_sigma.mpr
        ⟨mem_filter.mpr ⟨ai,hi⟩, mem_erase.mpr ⟨ac.symm,ci⟩⟩⟩
    exact bd (congrArg Sigma.fst (inj (aux b ab cb hb) (aux d ad cd hd) rfl))
  obtain ⟨a,b,c,d,_,ac,_,_,bd,_,ab,cb,cd,ad⟩ := hc
  have A := test a b c d ac bd ab cb cd ad
  have B := test b a d c bd ac (G.symm ab) (G.symm ad) (G.symm cd) (G.symm cb)
  have C := test c b a d ac.symm bd cb ab ad cd
  have D := test d a b c bd.symm ac (G.symm ad) (G.symm ab) (G.symm cb) (G.symm cd)
  rcases le_total (G.nbr a).card (G.nbr c).card with hac | hca <;>
    rcases le_total (G.nbr b).card (G.nbr d).card with hbd | hdb
  · rcases le_total (G.nbr c).card (G.nbr d).card with e | e
    · exact D (hac.trans e) e
    · exact C (hbd.trans e) e
  · rcases le_total (G.nbr c).card (G.nbr b).card with e | e
    · exact B (hac.trans e) e
    · exact C e (hdb.trans e)
  · rcases le_total (G.nbr a).card (G.nbr d).card with e | e
    · exact D e (hca.trans e)
    · exact A (hbd.trans e) e
  · rcases le_total (G.nbr a).card (G.nbr b).card with e | e
    · exact B e (hca.trans e)
    · exact A e (hdb.trans e)

lemma cost (G : Graph n) (w : ℕ) (hw : w ^ 3 ≤ 64 * (G.M + 1) ^ 4) :
    (1 + 2 * (G.active.card + G.M) + w) ^ 3 ≤ 729 * (G.M + 1) ^ 4 := by
  have ha : G.active.card ≤ G.M := by
    rw [G.size_ok]
    calc
      _ = ∑ _ ∈ G.active, 1 := by simp
      _ ≤ _ := sum_le_sum fun b hb => card_pos.mpr ((G.index_ok b).mp hb)
  by_cases e : w ≤ 4 * (G.M + 1)
  · calc
      _ ≤ (9 * (G.M + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) _
      _ = 729 * (G.M + 1) ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  · calc
      _ ≤ (2 * w) ^ 3 := Nat.pow_le_pow_left (by omega) _
      _ = 8 * w ^ 3 := by ring
      _ ≤ _ := by omega

end CFour

open CFour

theorem OMA.solution : type_of% @OMA.S_mo_379520_c2.main := by
  intro n G
  unfold run
  split
  next hd =>
    have hc : C4 G := by
      by_contra h
      exact (Nat.not_lt.mpr (dense h)) hd
    simp only [hc, iff_self, true_and, one_pow]
    constructor
    · have : 0 < (G.M + 1) ^ 4 := by positivity
      omega
    · intro _
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  next hd =>
    dsimp only
    split
    next hs =>
      have hc : C4 G := by
        by_contra h
        exact (Nat.not_lt.mpr (sparse h)) hs
      exact ⟨iff_of_true rfl hc, cost G 0 (by simp), fun h => (hd h).elim⟩
    next hs =>
      refine ⟨?_, cost G _ (le_of_not_gt hs), fun h => (hd h).elim⟩
      simp only [decide_eq_true_eq]
      exact detect
