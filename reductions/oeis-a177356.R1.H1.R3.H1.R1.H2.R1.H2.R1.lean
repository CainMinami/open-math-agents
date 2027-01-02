import OMAReductions.R_oeis_a177356_R1_H1_R3_H1_R1_H2_R1

-- Reduction oeis-a177356.R1.H1.R3.H1.R1.H2.R1.H2.R1
-- Credit: @Mate30012
-- Eight-step binary descent: five new residue classes modulo 512.
-- Weighted quotient intervals partition the canonical launch range.
-- The packed finite certificate stores one explicit parity-flip word
-- for each of the 5 × 256 cases, checked by ordinary kernel decide.

namespace OMA.R_oeis_a177356_R1_H1_R3_H1_R1_H2_R1_H2_R1
open OMA.S_oeis_a177356 (rumorSeq)

-- Finite table entries are packed 8-bit witnesses, verified by ordinary kernel decide.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem eight_steps (n x:Nat) (hn:512≤n) (hx:x<n)
    (hr:n%512=24 ∨ n%512=184 ∨ n%512=248 ∨ n%512=312 ∨ n%512=376) :
    ∃ z<n, z%2=0 ∧ rumorSeq 2 n z 8=rumorSeq 2 n x 8 := by
  let W : Nat → Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun k prev a => 2*prev (a/2)+(k+1)*(a%2))
  let loss : Nat → Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ prev a => if a%2=0 then 0 else 2*prev (a/2)+2)
  have normalized (n x k:Nat) (hx:x<n) : rumorSeq 2 n x k<n+k := by
    cases k with
    | zero => exact hx
    | succ k => change (2*rumorSeq 2 n x k)%(k+1+n)<n+(k+1)
                rw [show n+(k+1)=k+1+n by omega]
                exact Nat.mod_lt _ (by omega)

  have wordCert (n x k:Nat) (hx:x<n) :
      ∃ a<2^k, 2^k*x=a*n+W k a+rumorSeq 2 n x k ∧ rumorSeq 2 n x k+loss k a<n+k := by
    induction k with
    | zero =>
      refine ⟨0,by omega,?_⟩
      have HW:W 0 0=0 := rfl
      have HL:loss 0 0=0 := rfl
      change 2^0*x=0*n+W 0 0+x ∧ x+loss 0 0<n+0
      rw [HW,HL]
      omega
    | succ k ih =>
      obtain ⟨a,ha,he,hm⟩:=ih
      let y:=rumorSeq 2 n x k
      let z:=rumorSeq 2 n x (k+1)
      have hy:y<n+k := normalized n x k hx
      have hz:z<n+(k+1) := normalized n x (k+1) hx
      have Hpow:2^(k+1)*x=2*(2^k*x) := by rw [Nat.pow_succ',Nat.mul_assoc]
      have Hmul:=congrArg (fun a:Nat=>2*a) he
      rw [Nat.mul_add,Nat.mul_add] at Hmul
      change 2*(2^k*x)=2*(a*n)+2*W k a+2*y at Hmul
      have Hpow2:2^(k+1)=2*2^k := Nat.pow_succ'
      by_cases H:2*y<n+k+1
      · have hzy:z=2*y := by
          change (2*y)%(k+1+n)=2*y
          exact Nat.mod_eq_of_lt (by omega)
        refine ⟨2*a,by omega,?_⟩
        have HW:W (k+1) (2*a)=2*W k a := by
          change 2*W k ((2*a)/2)+(k+1)*((2*a)%2)=2*W k a
          rw [show (2*a)/2=a by omega,show (2*a)%2=0 by omega,Nat.mul_zero,Nat.add_zero]
        have HL:loss (k+1) (2*a)=0 := by
          change (if (2*a)%2=0 then 0 else 2*loss k ((2*a)/2)+2)=0
          rw [show (2*a)%2=0 by omega]; rfl
        change 2^(k+1)*x=(2*a)*n+W (k+1) (2*a)+z ∧ z+loss (k+1) (2*a)<n+(k+1)
        rw [Hpow,HW,HL,Nat.mul_assoc,hzy]
        omega
      · have hzy:z+(n+k+1)=2*y := by
          change (2*y)%(k+1+n)+(n+k+1)=2*y
          rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
          omega
        refine ⟨2*a+1,by omega,?_⟩
        have HW:W (k+1) (2*a+1)=2*W k a+(k+1) := by
          change 2*W k ((2*a+1)/2)+(k+1)*((2*a+1)%2)=_
          rw [show (2*a+1)/2=a by omega,show (2*a+1)%2=1 by omega,Nat.mul_one]
        have HL:loss (k+1) (2*a+1)=2*loss k a+2 := by
          change (if (2*a+1)%2=0 then 0 else 2*loss k ((2*a+1)/2)+2)=_
          rw [show (2*a+1)/2=a by omega,show (2*a+1)%2=1 by omega]; rfl
        change 2^(k+1)*x=(2*a+1)*n+W (k+1) (2*a+1)+z ∧ z+loss (k+1) (2*a+1)<n+(k+1)
        change y+loss k a<n+k at hm
        rw [Hpow,HW,HL,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
        omega

  have loss_bound (k a:Nat) : loss k a+2≤2^(k+1) := by
    induction k generalizing a with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      have H:=ih (a/2)
      have HP:2^(k+1+1)=2*2^(k+1) := Nat.pow_succ'
      change (if a%2=0 then 0 else 2*loss k (a/2)+2)+2≤2^(k+1+1)
      by_cases ha:a%2=0
      · rw [if_pos ha,HP]; omega
      · rw [if_neg ha,HP]; omega

  have adjacent (k a:Nat) (ha:a+1<2^k) : W k (a+1)+loss k a=W k a+k := by
    induction k generalizing a with
    | zero => omega
    | succ k ih =>
      let u:=a/2
      have HP:2^(k+1)=2*2^k := Nat.pow_succ'
      by_cases H:a%2=0
      · have ha':a=2*u := by dsimp [u]; omega
        have H1:(a+1)/2=a/2 := by omega
        have H2:(a+1)%2=1 := by omega
        change 2*W k ((a+1)/2)+(k+1)*((a+1)%2)+(if a%2=0 then 0 else 2*loss k (a/2)+2)=2*W k (a/2)+(k+1)*(a%2)+(k+1)
        rw [H1,H2,H,Nat.mul_one,Nat.mul_zero]; simp
      · have H0:a%2=1 := by omega
        have hu:u+1<2^k := by dsimp [u]; omega
        have H1:(a+1)/2=u+1 := by dsimp [u]; omega
        have H2:(a+1)%2=0 := by omega
        have HI:=ih u hu
        change 2*W k ((a+1)/2)+(k+1)*((a+1)%2)+(if a%2=0 then 0 else 2*loss k (a/2)+2)=2*W k (a/2)+(k+1)*(a%2)+(k+1)
        rw [H1,H2,H0,Nat.mul_zero,Nat.mul_one]
        change 2*W k (u+1)+0+(2*loss k u+2)=2*W k u+(k+1)+(k+1)
        omega

  have last_word (k:Nat) : W k (2^k-1)+k+2=2^(k+1) ∧ loss k (2^k-1)+2=2^(k+1) := by
    induction k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih =>
      have HP:2^(k+1)=2*2^k := Nat.pow_succ'
      have HP2:2^(k+1+1)=2*2^(k+1) := Nat.pow_succ'
      have Hp:0<2^k := Nat.pow_pos (by decide)
      have H1:(2^(k+1)-1)/2=2^k-1 := by omega
      have H2:(2^(k+1)-1)%2=1 := by omega
      change (2*W k ((2^(k+1)-1)/2)+(k+1)*((2^(k+1)-1)%2))+(k+1)+2=2^(k+1+1) ∧
        (if (2^(k+1)-1)%2=0 then 0 else 2*loss k ((2^(k+1)-1)/2)+2)+2=2^(k+1+1)
      rw [H1,H2,Nat.mul_one,HP2]
      change 2*W k (2^k-1)+(k+1)+(k+1)+2=2*2^(k+1) ∧ 2*loss k (2^k-1)+2+2=2*2^(k+1)
      omega
  let left (n k a:Nat) : Nat := a*n+W k a
  have left_next (n k a:Nat) (hn:2^(k+1)≤n) (ha:a+1<2^k) :
      left n k a+n+k-loss k a=left n k (a+1) := by
    have H:=adjacent k a ha
    have HL:=loss_bound k a
    simp only [left,Nat.add_mul,Nat.one_mul]
    omega

  have left_mono (n k a b:Nat) (hn:2^(k+1)≤n) (hab:a≤b) (hb:b<2^k) :
      left n k a≤left n k b := by
    induction b with
    | zero =>
      have H:a=0:=by omega
      rw [H] <;> exact Nat.le_refl _
    | succ b ih =>
      by_cases H:a=b+1
      · rw [H] <;> exact Nat.le_refl _
      · have HI:=ih (by omega) (by omega)
        have Hnext:=left_next n k b hn hb
        have HL:=loss_bound k b
        omega

  have apart (n k a b:Nat) (hn:2^(k+1)≤n) (hab:a<b) (hb:b<2^k) :
      left n k a+n+k-loss k a≤left n k b := by
    rw [left_next n k a hn (by omega)]
    exact left_mono n k (a+1) b hn (by omega) hb

  have right_end (n k a:Nat) (hn:2^(k+1)≤n) (ha:a<2^k) :
      left n k a+n+k-loss k a≤2^k*n := by
    let l:=2^k-1
    have hp:0<2^k := Nat.pow_pos (by decide)
    have hl:l+1=2^k := by dsimp [l]; omega
    have hlast:=last_word k
    change W k l+k+2=2^(k+1) ∧ loss k l+2=2^(k+1) at hlast
    have Hmul:=congrArg (fun z:Nat=>z*n) hl
    rw [Nat.add_mul,Nat.one_mul] at Hmul
    have Hend:left n k l+n+k-loss k l=2^k*n := by dsimp [left]; omega
    by_cases H:a=l
    · rw [H,Hend] <;> exact Nat.le_refl _
    · have Hapart:=apart n k a l hn (by omega) (by omega)
      have HL:=loss_bound k l
      omega

  have left_residue (n a:Nat) :
      left n 8 a=512*(a*(n/512))+(a*(n%512)+W 8 a) := by
    have H:=Nat.mod_add_div n 512
    unfold left
    calc
      a*n+W 8 a=a*(n%512+512*(n/512))+W 8 a := by rw [H]
      _=512*(a*(n/512))+(a*(n%512)+W 8 a) := by rw [Nat.mul_add]; ac_rfl

  -- The arithmetic table alone suffices to flip launch parity at step eight.
  have cover_from_table (n x:Nat) (hn:512≤n) (hx:x<n)
      (table:∀ a<256, ∃ b<256,
        (b*(n%512)+W 8 b+256)%512=(a*(n%512)+W 8 a)%512 ∧
        loss 8 b≤loss 8 a+((a+1)*(n%512)+7+W 8 a+1024-256-loss 8 a)%512) :
      ∃ z<n, z%2=0 ∧ rumorSeq 2 n z 8=rumorSeq 2 n x 8 := by
    by_cases H:x%2=0
    · exact ⟨x,hx,H,rfl⟩
    · have hxodd:x%2=1 := by omega
      obtain ⟨a,ha,he,hm⟩:=wordCert n x 8 hx
      let y:=rumorSeq 2 n x 8
      change a<256 at ha
      change 256*x=left n 8 a+y at he
      change y+loss 8 a<n+8 at hm
      obtain ⟨b,hb,hmod,hgap⟩:=table a ha
      let r:=n%512
      let A:=a*r+W 8 a
      let B:=b*r+W 8 b
      have HleftA:left n 8 a=512*(a*(n/512))+A := left_residue n a
      have HleftB:left n 8 b=512*(b*(n/512))+B := left_residue n b
      change (B+256)%512=A%512 at hmod
      have Hodd:(left n 8 a+y)%512=256 := by rw [←he]; omega
      have Hzero:(left n 8 b+y)%512=0 := by
        rw [HleftA] at Hodd
        rw [HleftB]
        omega
      let slack:=n+7-y-loss 8 a
      have Hslack:slack+y+loss 8 a=n+7 := by dsimp [slack]; omega
      have Hslackmod:slack%512=((a+1)*r+7+W 8 a+1024-256-loss 8 a)%512 := by
        change loss 8 b≤loss 8 a+((a+1)*r+7+W 8 a+1024-256-loss 8 a)%512 at hgap
        rw [Nat.add_mul,Nat.one_mul]
        have Hbound:=loss_bound 8 a
        change loss 8 a+2≤512 at Hbound
        have Hn:r+512*(n/512)=n := Nat.mod_add_div n 512
        rw [HleftA] at Hodd
        dsimp [A] at Hodd
        omega
      rw [←Hslackmod] at hgap
      have Hle:=Nat.mod_le slack 512
      have hyb:y+loss 8 b<n+8 := by omega
      let z:=2*((left n 8 b+y)/512)
      have hez:256*z=left n 8 b+y := by
        have HD:=Nat.mod_add_div (left n 8 b+y) 512
        dsimp [z]
        omega
      have hz0:z%2=0 := by dsimp [z]; omega
      have Hright:=right_end n 8 b hn hb
      have Hright':left n 8 b+n+8-loss 8 b≤256*n := Hright
      have hzn:z<n := by omega
      obtain ⟨c,hc,hec,hmc⟩:=wordCert n z 8 hzn
      let y':=rumorSeq 2 n z 8
      change c<256 at hc
      change 256*z=left n 8 c+y' at hec
      change y'+loss 8 c<n+8 at hmc
      have Hcb:c=b := by
        by_cases H:c<b
        · have Ha:=apart n 8 c b hn H hb
          omega
        · by_cases H':b<c
          · have Ha:=apart n 8 b c hn H' hc
            omega
          · omega
      rw [Hcb] at hec
      exact ⟨z,hzn,hz0,by change y'=y; omega⟩
  let residue (c:Nat):Nat := (#[24,184,248,312,376] : Array Nat).getD c 0

  let witnessCode : Nat → Nat := fun c => match c with
    | 0 => 7983704506413533583678335703571146923240616924885946269263575651050677979515286140951833533225495413994585025273889817532010431999542512503610078896030789547633043578541300274844332484238020500211376937211834548530044287468763813230102460492300636114899374163762572489391908392969814962705731693280915683551926834439871110736228144469886511134993580411962536517271419159220867352232477226617470349896303781892716387721446476657112809335923767974858746384597586481036258214610420154414141433763130890779206907211340928475235339201922660157423965052634776530676064723654314300145506877909458809097650844128696153807996
    | 1 => 379703079640211706933506941566043321899601094842585891186423971613042804935113940969942637205541827106890719487449080500596630464497956606311343254150327010795526725041462017126766422854098606501120680199609799599698523906285262183523904862328620024120958185410854285359735492393487194503193507796186658636227009391297301794382487095002999989003936609152041752174003542182610049538830525481739968749698800757493458236904195536246379745530303573644537880377294787049738305738685513784108576269867166570313676719099583665939008663727195257539036207359307187451518792455624015850450213875712670630356613690366601662509
    | 2 => 253955974333648991072940707174379289630316869086839499203070381878901320124210757659555540716837514904326494383151701160072062126119100751851247979908649246869938835946227365781090315985769949115029110997681056345049337583027893912605668085135788731927016208678052786274405855823530430237942976610940513526915416000048608797402448095238671185314190527288447755591538084172714049504102082765462039461517820680897562081727227420805023579795051653192343179472116709224848155621213395506350915679428457768029733869647717744942910681258045851247929515509817672151244647669297178822177165424746794122416498891080943730689
    | 3 => 379703079640211706933506941566043321899601094842585891186423971613019447256179567395299636596502441476308486119629938620155669092235853307424720504461236428369369106185151746303742896482317773557556137362165627746850728291984096460013716407476326946373042136344794834818542857813804655357405165184438584759949078566156114121516742479041024655419181198701432242915416994249501966373133768747902151445462895703477871478913673575161703409809355078644827220347331983756990528216161190141655684861561405891245224869097291942840988948943821991064062361787843428324349682294546459921022765111752305720505336703255835782161
    | 4 => 7983704506413533583678335703603020661946092005917437459422108981994653168058413909100342941259992068687249053415274461984687991935161165074399405624943222176628879713425935930007835836684629732703304669085099467786792384372548073033150701337706065031208910067272914093901491184253055002941867076477734299269566877493337105793659056689355664285667579697507086601256567034212078441198381827581028917509231107199352213116733967261858676735546033425743627759586782858237859304141338838470887832790036932448509811412519513915921815336883935658982173277129152191617759432063950838163225887480212458878456864556027614215484
    | _ => 0

  let witness (c a:Nat):Nat := ((witnessCode c) >>> (8*a))%256
  have table_ok : ∀ c:Fin 5, ∀ a:Fin 256,
      let r:=residue c.val
      let b:=witness c.val a.val
      b<256 ∧ (b*r+W 8 b+256)%512=(a.val*r+W 8 a.val)%512 ∧
        loss 8 b≤loss 8 a.val+((a.val+1)*r+7+W 8 a.val+1024-256-loss 8 a.val)%512 := by
    decide
  have hres:∃ c:Fin 5,residue c.val=n%512 := by
    rcases hr with H|H|H|H|H
    · exact ⟨0,H.symm⟩
    · exact ⟨1,H.symm⟩
    · exact ⟨2,H.symm⟩
    · exact ⟨3,H.symm⟩
    · exact ⟨4,H.symm⟩
  obtain ⟨c,hc⟩:=hres
  apply cover_from_table n x hn hx
  intro a ha
  have H:=table_ok c ⟨a,ha⟩
  let b:=witness c.val a
  change b<256 ∧ (b*(residue c.val)+W 8 b+256)%512=(a*(residue c.val)+W 8 a)%512 ∧
    loss 8 b≤loss 8 a+((a+1)*(residue c.val)+7+W 8 a+1024-256-loss 8 a)%512 at H
  rw [hc] at H
  exact ⟨b,H⟩

theorem restart (b m s t u:Nat) :
    rumorSeq b m s (t+u)=rumorSeq b (m+t) (rumorSeq b m s t) u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    change (b*rumorSeq b m s (t+u))%(t+u+1+m)=
      (b*rumorSeq b (m+t) (rumorSeq b m s t) u)%(u+1+(m+t))
    rw [ih,show t+u+1+m=u+1+(m+t) by omega]

theorem zero_stays (b n k:Nat) : rumorSeq b n 0 k=0 := by
  induction k with
  | zero => rfl
  | succ k ih => change (b*rumorSeq b n 0 k)%(k+1+n)=0; rw [ih,Nat.mul_zero,Nat.zero_mod]

theorem tail_hit {b n x:Nat} (t:Nat) (h:∃ k,rumorSeq b n x k=0) :
    ∃ k,rumorSeq b (n+t) (rumorSeq b n x t) k=0 := by
  obtain ⟨k,hk⟩:=h
  refine ⟨k,?_⟩
  rw [←restart,Nat.add_comm t k,restart,hk,zero_stays]

theorem eight_row_good (n x:Nat) (hn:512≤n) (hx:x<n)
    (hr:n%512=24 ∨ n%512=184 ∨ n%512=248 ∨ n%512=312 ∨ n%512=376)
    (prior : ∀ m < n, ∀ y < m, ∃ k, rumorSeq 2 m y k = 0) :
    ∃ k,rumorSeq 2 n x k=0 := by
  obtain ⟨z,hz,hze,he⟩:=eight_steps n x hn hx hr
  let u:=z/2
  have hu:u<n-1 := by dsimp [u]; omega
  obtain ⟨k,hk⟩:=prior (n-1) (by omega) u hu
  have hfirst:rumorSeq 2 (n-1) u 1=z := by
    change (2*u)%(1+(n-1))=z
    rw [show 2*u=z by dsimp [u]; omega,show 1+(n-1)=n by omega,Nat.mod_eq_of_lt hz]
  obtain ⟨l,hl⟩:=tail_hit 1 ⟨k,hk⟩
  rw [hfirst,show n-1+1=n by omega] at hl
  obtain ⟨d,hd⟩:=tail_hit 8 ⟨l,hl⟩
  rw [he] at hd
  exact ⟨8+d,(restart 2 n x 8 d).trans hd⟩

/-- The remaining offsets in the residue-24 branch, after exact eight-step descent. -/
def H1 : Prop :=
  ∀ n x : Nat, 600 < n → 32 ≤ n → n % 4 = 0 → n % 32 ≠ 12 → n % 32 ≠ 20 →
    n % 32 = 24 → n % 512 ≠ 24 → n % 512 ≠ 184 → n % 512 ≠ 248 →
    n % 512 ≠ 312 → n % 512 ≠ 376 → x < n → x % 2 = 1 →
    (∀ k < n, ∀ z < k, ∃ t, rumorSeq 2 k z t = 0) →
    ∃ t, rumorSeq 2 n x t = 0

/-- The other allowed offset residues, unchanged. -/
def H2 : Prop :=
  ∀ n x : Nat, 600 < n → 32 ≤ n → n % 4 = 0 → n % 32 ≠ 12 → n % 32 ≠ 20 →
    n % 32 ≠ 24 → x < n → x % 2 = 1 →
    (∀ k < n, ∀ z < k, ∃ t, rumorSeq 2 k z t = 0) →
    ∃ t, rumorSeq 2 n x t = 0

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H1_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 n x hlo hn hd h12 h20 hx hodd prior
  by_cases H:n%512=24 ∨ n%512=184 ∨ n%512=248 ∨ n%512=312 ∨ n%512=376
  · exact eight_row_good n x (by omega) hx H prior
  · by_cases H24:n%32=24
    · exact h1 n x hlo hn hd h12 h20 H24 (by omega) (by omega) (by omega)
        (by omega) (by omega) hx hodd prior
    · exact h2 n x hlo hn hd h12 h20 H24 hx hodd prior

end OMA.R_oeis_a177356_R1_H1_R3_H1_R1_H2_R1_H2_R1
