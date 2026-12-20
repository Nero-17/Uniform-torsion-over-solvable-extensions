import HilbertAffineCover
import HilbertDecidedCut
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 5000000

open GeometricFamily.Ranked.ChildTags
theorem affine_decided_cut_count {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    (f : ∀ i, U.X i ⟶ Y) (mapBase : ∀ i, f i ≫ q = U.f i ≫ p)
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (interp : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertChartInterpretation U p q f id valid orbit D L))
    [Fintype U.I₀] {r : U.I₀ → ℕ}
    (E : ∀ i, List (Formula K (Fin (r i))))
    (charts : ∀ i, U.X i ≅ Spec (.of (affineEquations (E i))))
    (base : ∀ i, (charts i).hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap K (affineEquations (E i)))) = U.f i ≫ p)
    (degree : ℕ)
    (good : ∀ i e, 1 ≤ e → e ≤ degree → (cutRanked (hilbertEquations (E i)) e).family.FibreAt ℂ)
    (solvers : primeSolverReference) (ext : NormalizedExtension)
    (model : ∀ (d : Ranked K) (m : ℕ),
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      0 < m → AtlasPowerMap d) :
    ∃ b : U.I₀ → ℕ → ℕ,
      (∀ i e, 1 ≤ e → e ≤ degree → Tree (cutRanked (hilbertEquations (E i)) e) (b i e)) ∧
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = f i) ∧ g ≫ q = p ∧ IsIso g ∧
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L ≤ degree →
        Finite (markedPoints q L) ∧ Nat.card (markedPoints q L) ≤ ∑ i, degreeMaximum degree (b i) := by
  exact decided_cut_count U p q refs f mapBase α field rep valid orbit D ok interp
    (fun i => hilbertEquations (E i)) degree good solvers ext model
    (fun L _ _ _ _ => hilbert_affine_cover U p E charts base L)

#print axioms affine_decided_cut_count
end Q473Plus.Effect.Payload
