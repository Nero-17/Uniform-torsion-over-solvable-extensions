import Q473StrataLiftN
import Q473StrataEmptyFiberN
import Q473StrataInterfacesL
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
open AlgebraicGeometry Topology
variable (n : ℕ) (L G : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
  (b q : EquationCode (baseIndex x ⊕ pointIndex J x))
local notation "srcO" => (Strat23Support.tableFamily J F cs f N (⟨x,n,L,G⟩ : wideNode J D))
local notation "cutO" => (Strat23Support.tableFamily J F cs f N (⟨x,n,b :: L,q :: G⟩ : wideNode J D))
theorem effectiveSplitReady21 {R S : Type} [CommRing R] [CommRing S]
    (par : tabOK ⟨x,n,L,G⟩) (outside : tabOK ⟨x,n,q :: b :: L,G⟩)
    (inside : Good cutO)
    (baseDrop : (tabRank ⟨x,n,q :: b :: L,G⟩).2 < (tabRank ⟨x,n,L,G⟩).2)
    {s : ℕ} (small : s < (size srcO).1)
    (parent : cutO.B → srcO.B) (B : S) (chart : srcO.X → PrimeSpectrum S)
    (cont : Continuous chart) (baseChart : srcO.B → PrimeSpectrum R) (u : R)
    (ι : cutO.X → srcO.X) (emb : IsInducing ι)
    (aboveBase : ∀ y : cutO.X, srcO.π (ι y) = parent (cutO.π y))
    (closed : ∀ y ∈ cutO.total, B ∈ (chart (ι y)).asIdeal)
    (cut : ∀ y ∈ cutO.total, u ∉ (baseChart (srcO.π (ι y))).asIdeal)
    (irr : ∀ t ∈ baseChart ⁻¹' (PrimeSpectrum.basicOpen u : Set (PrimeSpectrum R)),
      IrreducibleSpace ↥(srcO.π ⁻¹' {t}))
    (dim : ∀ t ∈ baseChart ⁻¹' (PrimeSpectrum.basicOpen u : Set (PrimeSpectrum R)),
      topologicalKrullDim ↥(srcO.π ⁻¹' {t}) ≤ s)
    (live : ∀ t ∈ baseChart ⁻¹' (PrimeSpectrum.basicOpen u : Set (PrimeSpectrum R)),
      ∃ y : srcO.X, srcO.π y = t ∧ B ∉ (chart y).asIdeal) :
    readyT (tabRank ⟨x,n,L,G⟩) (.inr ⟨x,n,b :: L,G⟩) := by
  have sub : parent '' (cutO.π '' cutO.total) ⊆
      baseChart ⁻¹' (PrimeSpectrum.basicOpen u : Set (PrimeSpectrum R)) := by
    rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    rw [← aboveBase y]
    exact cut y hy
  have drop := denominatorEffectiveLex21 (G := srcO) (H := cutO) inside small parent
    _ sub irr dim B chart cont live ι emb aboveBase closed
  exact interfacesSplitSupport21 F J E D cs f N eB eX z P rep cross (x := x)
    n L G b q par outside inside baseDrop drop.1

#print axioms effectiveSplitReady21
end Q473Plus.Effect.FiniteProof

