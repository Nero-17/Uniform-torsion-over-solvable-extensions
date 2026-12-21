import Q473StrataClosedPrefixGood
import AtlasStrat23Support
import Q473StrataInterfacesL
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload MvPolynomial Strat22 Extend19 Leaf19 Degree SearchProgramRoot Payload.GeometricFamily
set_option backward.isDefEq.respectTransparency false
theorem chartOutsideGood75 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (q b g : MvPolynomial (B ⊕ T) K)
    (p : Good (chartFamily E g)) : Good (chartFamily (q :: b :: E) g) :=
  chartPrefixGood24 (b :: E) q g (chartPrefixGood24 E b g p)

theorem tableOutsideGood75 {I : Type} (F : ℕ → Type) [∀ n, Field (F n)]
    (J : I → Type) (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {D : ℕ} {x : WidthKey I D} (n : ℕ)
    (L G : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (b q : EquationCode (baseIndex x ⊕ pointIndex J x))
    (parent : Good (tableFamily J F cs f N ⟨x,n,L,G⟩)) :
    Good (tableFamily J F cs f N ⟨x,n,q :: b :: L,G⟩) := by
  let c := layerCoeff F cs f N n
  exact chartOutsideGood75 (L.map (decodeEquation c)) (decodeEquation c q)
    (decodeEquation c b) (G.map (decodeEquation c)).prod parent
#print axioms tableOutsideGood75
end Q473Plus.Effect.FiniteProof.Strat23Support

