import InnerUnion84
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
def PatchLiveNative23 {K : Type} [Field K] (A0 C : GeometricFamily K) : Prop :=
            ∀ x : C.X, ∃ b ∈ A0.base,
              let F := ↥(Subtype.val ⁻¹' A0.total : Set ↥(A0.π ⁻¹' {b}))
              let D := ↥(Subtype.val ⁻¹' C.total : Set ↥(C.π ⁻¹' {C.π x}))
              NoetherianSpace F ∧ ∃ (ι : Type) (_ : Fintype ι) (V : ι → Set F), (∀ i, IsOpen (V i)) ∧
                (∀ A ∈ irreducibleComponents F, (size A0).1.pred ≤ topologicalKrullDim ↥A →
                  ∃ i, (A ∩ V i).Nonempty) ∧
                ∃ g : D → F, IsInducing g ∧ ∀ z, g z ∉ ⋃ i, V i

private theorem patchUnionNative23 {K : Type} [Field K] (A0 C : GeometricFamily K)
    (live : PatchLiveNative23 A0 C) :
            ∀ x : C.X, ∃ b ∈ A0.base,
              let F := ↥(Subtype.val ⁻¹' A0.total : Set ↥(A0.π ⁻¹' {b}))
              let D := ↥(Subtype.val ⁻¹' C.total : Set ↥(C.π ⁻¹' {C.π x}))
              NoetherianSpace F ∧ ∃ (k : ℕ) (V : Fin k → Set F), (∀ i, IsOpen (V i)) ∧
                (∀ A ∈ irreducibleComponents F, (size A0).1.pred ≤ topologicalKrullDim ↥A →
                  ∃ i, (A ∩ V i).Nonempty) ∧
                ∃ g : D → F, IsInducing g ∧ ∀ z i, g z ∉ V i := by
  intro y
  obtain ⟨u,hu,noeth,ι,_,V,op,hit,g,hg,avoid⟩ := live y
  refine ⟨u,hu,noeth,1,fun _ => ⋃ i, V i,fun _ => isOpen_iUnion op,?_,g,hg,?_⟩
  · intro A ha hdim
    obtain ⟨i,z,hz,hv⟩ := hit A ha hdim
    exact ⟨0,z,hz,Set.mem_iUnion.mpr ⟨i,hv⟩⟩
  · exact fun w _ => avoid w

theorem innerPatch90 (n : ℕ)
    (L G : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (b q : EquationCode (baseIndex x ⊕ pointIndex J x))
    (parent : tabOK ⟨x,n,L,G⟩)
    (outside : tabOK ⟨x,n,q :: b :: L,G⟩)
    (baseDrop : (tabRank ⟨x,n,q :: b :: L,G⟩).2 < (tabRank ⟨x,n,L,G⟩).2)
    (hr : 0 < (tabRank ⟨x,n,L,G⟩).1)
    (live : PatchLiveNative23
      (Strat23Support.tableFamily J F cs f N ⟨x,n,L,G⟩)
      (Strat23Support.tableFamily J F cs f N ⟨x,n,b :: L,q :: G⟩)) :
    readyT (tabRank ⟨x,n,L,G⟩) (.inr ⟨x,n,b :: L,G⟩) := by
  exact innerUnion84 F J E D cs f N eB eX z P rep cross (x := x) n L G b q parent outside baseDrop hr
    (patchUnionNative23
      (Strat23Support.tableFamily J F cs f N ⟨x,n,L,G⟩)
      (Strat23Support.tableFamily J F cs f N ⟨x,n,b :: L,q :: G⟩) live)

#print axioms innerPatch90
end Q473Plus.Effect.FiniteProof

