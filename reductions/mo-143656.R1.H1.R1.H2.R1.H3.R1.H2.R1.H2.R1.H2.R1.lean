import OMAReductions.R_mo_143656_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
open Finset
namespace OMA.R_mo_143656_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop :=
  ∀ (k:ℕ) (L:Fin 3→Fin (4*k)→Fin k),
    ∀ T:Finset (Fin (4*k)),
    let E:=fun x y=>∃ i,L i x=L i y
    let N:=fun v=>T.filter (fun w=>w≠v∧E v w)
    let P:=fun v (c:Fin (4*k)→Fin 6)=>((T.erase v:Finset _):Set _).Pairwise (fun x y=>E x y→c x≠c y)
    let r:=fun v (c:Fin (4*k)→Fin 6) a=>((N v).filter (fun w=>c w=a)).card
    let S:=fun v c=>(univ:Finset (Fin 6)).filter (fun a=>r v c a=1)
    let K:=fun C:Finset (Fin (4*k))=>C⊆T∧C.card=4∧(∀ x∈C,∀ y∈C,x≠y→E x y)
    let Row:=fun C:Finset (Fin (4*k))=>∃ i:Fin 3,∃ a:Fin k,∀ x∈C,L i x=a
    let X:=fun v c C=>v∈C∧K C∧
      (∀ x∈C,∀ y∈T,y∉C→E x y→c y∉S v c)∧
      (∀ x∈C,x=v∨c x∈S v c)∧
      (∀ x∈C,∀ a∉S v c,((N x).filter (fun z=>z∉C∧c z=a)).card=2)
    let Sep:=∀ v∈T,∀ c,P v c→∀ C Q,X v c C→K Q→C≠Q→
      (Row C→(C∩Q).card≤1)∧(¬Row C→¬Row Q→C∩Q≠{v})
    (∀ v∈T,∀ c,P v c→∃ C,X v c C)→Sep→
    ∀ v∈T,∀ f,P v f→∀ C,X v f C→Row C→∀ w x y,C={v,w,x,y}→v≠w→v≠x→v≠y→w≠x→w≠y→x≠y→∀ a b c d:Fin 6,f v=a→f w=a→f x=b→f y=c→a≠b→a≠d→b≠d→a≠c→b≠c→c≠d→a∈S v f→b∈S v f→c∈S v f→d∉S v f→let D:Finset (Fin 6):={a,b,d};let U:=(T\C).filter (fun z=>f z∈D);∀ h,(∀ z∈U,h z∈D)→(U:Set _).Pairwise (fun p q=>E p q→h p≠h q)→let B:=fun p=>(N p).filter (fun q=>q∉C∧f q=d);(∃ t∈D,∀ p∈C,∀ q∈B p,h q=t)∨(∃ t∈D,∀ p∈C,(B p).image h=D.erase t)

def H2 : Prop :=
  ∀ (k:ℕ) (L:Fin 3→Fin (4*k)→Fin k),
    (∀ i a,Nat.card {v // L i v=a}=4)→Function.Injective (fun v i=>L i v)→
    ∀ T:Finset (Fin (4*k)),
    let E:=fun x y=>∃ i,L i x=L i y
    let N:=fun v=>T.filter (fun w=>w≠v∧E v w)
    let P:=fun v (c:Fin (4*k)→Fin 6)=>((T.erase v:Finset _):Set _).Pairwise (fun x y=>E x y→c x≠c y)
    let r:=fun v (c:Fin (4*k)→Fin 6) a=>((N v).filter (fun w=>c w=a)).card
    let S:=fun v c=>(univ:Finset (Fin 6)).filter (fun a=>r v c a=1)
    let K:=fun C:Finset (Fin (4*k))=>C⊆T∧C.card=4∧(∀ x∈C,∀ y∈C,x≠y→E x y)
    let Row:=fun C:Finset (Fin (4*k))=>∃ i:Fin 3,∃ a:Fin k,∀ x∈C,L i x=a
    let X:=fun v c C=>v∈C∧K C∧
      (∀ x∈C,∀ y∈T,y∉C→E x y→c y∉S v c)∧
      (∀ x∈C,x=v∨c x∈S v c)∧
      (∀ x∈C,∀ a∉S v c,((N x).filter (fun z=>z∉C∧c z=a)).card=2)
    let Sep:=∀ v∈T,∀ c,P v c→∀ C Q,X v c C→K Q→C≠Q→
      (Row C→(C∩Q).card≤1)∧(¬Row C→¬Row Q→C∩Q≠{v})
    let High:=∀ v∈T,∀ g,P v g→∃ h C,P v h∧X v h C∧S v h=S v g∧
      ∃ p∈T,p∉C∧h p∈S v h∧3≤((N p).filter (fun z=>z∉C∧h z∈S v h)).card
    (∀ v∈T,(N v).card=9)→
    (∀ v∈T,∀ c,P v c→∀ a,r v c a=1∨r v c a=2)→
    (∀ v∈T,∀ c,P v c→∃ C,X v c C)→
    let adv:=fun v w (c:Fin (4*k)→Fin 6) x=>if x=v then c w else c x
    T.Nonempty→
    (¬∃ Q⊆T,Q.card=6∧(Q:Set _).Pairwise E)→
    (∀ v∈T,∃ c,P v c)→
    (∀ v∈T,∀ c,P v c→∀ w∈N v,c w∈S v c→S w (adv v w c)=S v c)→
    Sep→(High∧(∃ v∈T,∀ Q,K Q→v∈Q→Row Q))→
    (∀ v∈T,∀ f,P v f→∀ C,X v f C→Row C→∀ w x y,C={v,w,x,y}→v≠w→v≠x→v≠y→w≠x→w≠y→x≠y→∀ a b c d:Fin 6,f v=a→f w=a→f x=b→f y=c→a≠b→a≠d→b≠d→a≠c→b≠c→c≠d→a∈S v f→b∈S v f→c∈S v f→d∉S v f→let D:Finset (Fin 6):={a,b,d};let U:=(T\C).filter (fun z=>f z∈D);∀ h,(∀ z∈U,h z∈D)→(U:Set _).Pairwise (fun p q=>E p q→h p≠h q)→let B:=fun p=>(N p).filter (fun q=>q∉C∧f q=d);(∃ t∈D,∀ p∈C,∀ q∈B p,h q=t)∨(∃ t∈D,∀ p∈C,(B p).image h=D.erase t))→False

theorem main : H1 → H2 → OMA.R_mo_143656_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k L full inj T
  dsimp only
  intro hd rr ex hne hK hp st sep high
  exact h2 k L full inj T hd rr ex hne hK hp st sep high (h1 k L T ex sep)
end OMA.R_mo_143656_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
