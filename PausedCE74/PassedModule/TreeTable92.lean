import TreeActual72
import ActiveInner90
import Q473StrataActualInner
import Q473StrataInterfacesL
import AtlasStrat23FibreDrop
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

open MvPolynomial
set_option backward.isDefEq.respectTransparency false
open Topology TopologicalSpace
theorem treeTable92 (n : ℕ)
    (L G : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (b q : EquationCode (baseIndex x ⊕ pointIndex J x))
    (parent : tabOK ⟨x,n,L,G⟩)
    (hr : 0 < (tabRank ⟨x,n,L,G⟩).1)
    (hits : let A := Strat23Support.tableFamily J F cs f N ⟨x,n,L,G⟩
            let c := layerCoeff F cs f N n
            let R := Strat23Support.chartIdeal (L.map (decodeEquation c)) (G.map (decodeEquation c)).prod
            ∀ u : A.X, u ∈ PrimeSpectrum.basicOpen
              (Ideal.Quotient.mk R (rename some (decodeEquation c q))) →
              let H := ↥(Subtype.val ⁻¹' A.total : Set ↥(A.π ⁻¹' {A.π u}))
              NoetherianSpace H ∧ ∀ Z ∈ irreducibleComponents H,
                (size A).1.pred ≤ topologicalKrullDim ↥Z →
                ∃ z ∈ Z, z.val.val ∈ PrimeSpectrum.basicOpen
                  (Ideal.Quotient.mk R (rename some (decodeEquation c b)))) :
    readyT (tabRank ⟨x,n,L,G⟩) (.inr ⟨x,n,b :: L,q :: G⟩) ∧
    ∀ (y : baseIndex x → AlgebraicClosure (F n))
      (v : {z // activeWide68 J F cs f N x (n,L,G) y z}),
      v ∈ Set.range (innerEmbedding90 J F cs f N x (n,L,G) b q y) ↔
        aeval (Sum.elim y v.val) (decodeEquation (layerCoeff F cs f N n) b) = 0 ∧
        aeval (Sum.elim y v.val) (decodeEquation (layerCoeff F cs f N n) q) ≠ 0 := by
  refine ⟨?_,fun y v => innerImage90 J F cs f N x (n,L,G) b q y v⟩
  let c := layerCoeff F cs f N n
  have inside : tabOK ⟨x,n,b :: L,q :: G⟩ := by
    have h := chartActualInnerGood24 (L.map (decodeEquation c))
      (decodeEquation c b) (decodeEquation c q) (G.map (decodeEquation c)).prod parent
    simpa only [Strat23Support.tableFamily,List.map_cons,List.prod_cons,c] using h
  refine .lower _ inside ?_
  have drop := chartInnerComponentRank72 (L.map (decodeEquation c))
    (decodeEquation c b) (decodeEquation c q) (G.map (decodeEquation c)).prod parent hr hits
  change Prod.Lex (· < ·) (· < ·) (tabRank ⟨x,n,b :: L,q :: G⟩) (tabRank ⟨x,n,L,G⟩)
  simpa only [Strat23Support.tableFamily,List.map_cons,List.prod_cons,c] using drop

#print axioms treeTable92
end Q473Plus.Effect.FiniteProof
