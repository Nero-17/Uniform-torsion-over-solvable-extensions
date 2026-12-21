import Q473StrataLiftJ
import CommonChartGood
import AtlasStrat23SameCut
import AtlasStrat23ReadyTable
import AtlasStrat23ConsGood
import AtlasStrat23LeafHit
import AtlasStrat23OneCut
import AtlasStrat23Support
import CommonBranchStrata
namespace Q473Plus.Effect.FiniteProof
open Extend19 Leaf19 Payload Degree SearchProgramRoot Extend19 Payload.GeometricFamily
variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {p r : WidthKey I D → ℕ}
    (eB : ∀ x : WidthKey I D, baseIndex x ≃ Fin (p x))
    (eX : ∀ x : WidthKey I D, pointIndex J x ≃ Fin (r x))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))
    (cross : wideNode J D → Instruction (ℕ ⊕ wideNode J D) → ℕ → Bool)

    [DecidableEq (wideNode J D)] [Encodable (wideNode J D)]
    {x : WidthKey I D}
open Strat22 Strat23Support
set_option maxHeartbeats 2400000
local notation "tabOK" => (fun w : wideNode J D => Good (Strat23Support.tableFamily J F cs f N w))
local notation "tabRank" => (fun w : wideNode J D => size (Strat23Support.tableFamily J F cs f N w))
local notation "dispatchT" => (inputDispatch J E D (wideStart J))
local notation "readyT" => Preparation (rootCheck dispatchT (wideRules J D
    (wideInsideCheck J D eB eX F cs f N z P rep) cross))
    (entryGood dispatchT tabOK) (entryRank dispatchT tabRank)

open AlgebraicGeometry Topology
variable (n : ℕ) (L Gs : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
  (q : EquationCode (baseIndex x ⊕ pointIndex J x))



theorem interfacesFibreReady21 {S : Type} [CommRing S]
    (h : Good (Strat23Support.tableFamily J F cs f N (⟨x,n,q :: L,Gs⟩ : wideNode J D))) {s : ℕ} (small : s < (size (Strat23Support.tableFamily J F cs f N (⟨x,n,L,Gs⟩ : wideNode J D))).1)
    (parent : (Strat23Support.tableFamily J F cs f N (⟨x,n,q :: L,Gs⟩ : wideNode J D)).B → (Strat23Support.tableFamily J F cs f N (⟨x,n,L,Gs⟩ : wideNode J D)).B)
    (irr : ∀ b ∈ (Strat23Support.tableFamily J F cs f N (⟨x,n,q :: L,Gs⟩ : wideNode J D)).base, IrreducibleSpace ↥((Strat23Support.tableFamily J F cs f N (⟨x,n,L,Gs⟩ : wideNode J D)).π ⁻¹' {parent b}))
    (dim : ∀ b ∈ (Strat23Support.tableFamily J F cs f N (⟨x,n,q :: L,Gs⟩ : wideNode J D)).base, topologicalKrullDim ↥((Strat23Support.tableFamily J F cs f N (⟨x,n,L,Gs⟩ : wideNode J D)).π ⁻¹' {parent b}) ≤ s)
    (B : S) (chart : (Strat23Support.tableFamily J F cs f N (⟨x,n,L,Gs⟩ : wideNode J D)).X → PrimeSpectrum S) (cont : Continuous chart)
    (op : IsOpenMap (Strat23Support.tableFamily J F cs f N (⟨x,n,L,Gs⟩ : wideNode J D)).π) (η : (Strat23Support.tableFamily J F cs f N (⟨x,n,L,Gs⟩ : wideNode J D)).X) (nz : B ∉ (chart η).asIdeal)
    (ι : (Strat23Support.tableFamily J F cs f N (⟨x,n,q :: L,Gs⟩ : wideNode J D)).X → (Strat23Support.tableFamily J F cs f N (⟨x,n,L,Gs⟩ : wideNode J D)).X) (emb : IsInducing ι)
    (overBase : ∀ y : (Strat23Support.tableFamily J F cs f N (⟨x,n,q :: L,Gs⟩ : wideNode J D)).X, (Strat23Support.tableFamily J F cs f N (⟨x,n,L,Gs⟩ : wideNode J D)).π (ι y) = parent ((Strat23Support.tableFamily J F cs f N (⟨x,n,q :: L,Gs⟩ : wideNode J D)).π y))
    (closed : ∀ y ∈ (Strat23Support.tableFamily J F cs f N (⟨x,n,q :: L,Gs⟩ : wideNode J D)).total, B ∈ (chart (ι y)).asIdeal) :
    ∃ V : Set (Strat23Support.tableFamily J F cs f N (⟨x,n,L,Gs⟩ : wideNode J D)).B, IsOpen V ∧ (Strat23Support.tableFamily J F cs f N (⟨x,n,L,Gs⟩ : wideNode J D)).π η ∈ V ∧
      (∀ b ∈ V, ∃ y : (Strat23Support.tableFamily J F cs f N (⟨x,n,L,Gs⟩ : wideNode J D)).X, (Strat23Support.tableFamily J F cs f N (⟨x,n,L,Gs⟩ : wideNode J D)).π y = b ∧ B ∉ (chart y).asIdeal) ∧
      (parent '' (Strat23Support.tableFamily J F cs f N (⟨x,n,q :: L,Gs⟩ : wideNode J D)).base ⊆ V →
        (size (Strat23Support.tableFamily J F cs f N (⟨x,n,q :: L,Gs⟩ : wideNode J D))).1 < (size (Strat23Support.tableFamily J F cs f N (⟨x,n,L,Gs⟩ : wideNode J D))).1 ∧
        readyT (tabRank ⟨x,n,L,Gs⟩) (.inr ⟨x,n,q :: L,Gs⟩)) := by
  obtain ⟨V,vo,ve,live,drop⟩ :=
    denominatorOpenLex21 (G := (Strat23Support.tableFamily J F cs f N (⟨x,n,L,Gs⟩ : wideNode J D))) (H := (Strat23Support.tableFamily J F cs f N (⟨x,n,q :: L,Gs⟩ : wideNode J D))) h small parent irr dim
      B chart cont op η nz ι emb overBase closed
  refine ⟨V,vo,ve,live,?_⟩
  intro sub
  obtain ⟨lt,lex⟩ := drop sub
  exact ⟨lt,.lower _ h lex⟩

#print axioms interfacesFibreReady21
end Q473Plus.Effect.FiniteProof
