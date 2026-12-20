import CommonGeometryCount
import SearchLeaf19TowerStart
import SearchRootWideFirst
namespace Q473Plus.Effect.FiniteProof
open Payload Leaf19 Degree SearchProgramRoot Extend19 Payload.GeometricFamily
variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))

theorem affineFirstCount (zero : cs 0 = scalarValue c) (l : List I) (allI : ∀ i, i ∈ l)
    (dim : ∀ i, Ring.KrullDimLE 0 (MvPolynomial (J i) (F 0) ⧸
      Ideal.span {q | q ∈ (E i).map (decodeEquation c)})) :
    let proj := fun (_ : wideNode J D) (_ : ℕ) => (none : Option (wideNode J D × List (wideNode J D)))
    let lift := fun (_ : wideNode J D) (_ : ℕ) => (none : Option (ℕ × wideNode J D))
    letI := wideDecidableEq J D
    letI := wideEncodable J D
    let roots := (labels l D).map (Sum.inl : ℕ → ℕ ⊕ wideNode J D)
    let verify := rootCheck (inputDispatch J E D (wideStart J)) (wideRules J D (wideInsideCheck J D baseEquiv (pointEquiv J e) F cs f N z P rep) (geometricRules proj lift))
    let run := fun n => post (parseCode verify) ((Encodable.decode (α := List ℕ) n).getD []) []
    ∃ n, (∀ x ∈ roots, x ∈ (run n).map Prod.fst) ∧
      (∀ k < n, ¬ (∀ x ∈ roots, x ∈ (run k).map Prod.fst)) ∧
      ∀ (L : Type) [Field L] [Algebra (F 0) L] [FiniteDimensional (F 0) L],
      Module.finrank (F 0) L ≤ D → ∀ (Y : Type)
      (chart : (Σ i, points {p | p ∈ (E i).map (decodeEquation c)} L) → Y),
      Function.Surjective chart → Finite Y ∧ Nat.card Y ≤
        batchProgramBound (batchRoot (I := I) Sum.inl D) D (run n) := by
  intro proj lift
  letI := wideDecidableEq J D
  letI := wideEncodable J D
  let good : wideNode J D → Prop := fun a => wideTableZero J D F cs f N a.1 a.2
  refine geometryFirstCount F J E D c cs f N e z P rep proj lift zero l allI good
    (fun _ => (0,0)) ?_ ?_ ?_ ?_
  · rintro ⟨x,a⟩ h
    exact wideZeroReady J D baseEquiv (pointEquiv J e) F cs f N z P rep x a h
  · intro x
    exact wideTowerInitialZero J E D F c cs f N zero x (dim x.1)
  · intro a t b fs h
    simp [proj] at h
  · intro a t d b h
    simp [lift] at h
#print axioms affineFirstCount
end Q473Plus.Effect.FiniteProof