import AtlasCutCharts
import HilbertRecognize
import HilbertPointBound

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

open GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 5000000

theorem recognize_cut_count {K R I : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    (f : ∀ i, U.X i ⟶ Y) (mapBase : ∀ i, f i ≫ q = U.f i ≫ p)
    (c : R → K) (one : R) (solve : Query R Empty → Bool)
    (correct : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      ∀ a, solve a = true ↔ Query.holds c a (Empty.elim : Empty → L))
    {n : ℕ} (valid : Query R (Fin n)) (orbit : Query R (Fin n ⊕ Fin n))
    (D : PresentationCode R n) (ok : Query.checkOrbit solve one valid orbit D = true)
    (interp : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertChartInterpretation U p q f c valid orbit D L))
    [Fintype I] {T : I → Type} [∀ i, Finite (T i)]
    (eqs : ∀ i, Set (MvPolynomial (T i) K)) (degree : ℕ)
    (good : ∀ i e, 1 ≤ e → e ≤ degree → (cutRanked (eqs i) e).family.FibreAt ℂ)
    (solvers : primeSolverReference) (ext : NormalizedExtension)
    (model : ∀ (d : Ranked K) (m : ℕ),
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      0 < m → AtlasPowerMap d) 
    (cover : ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
      Module.finrank K L ≤ degree → ∃ chart : (Σ i, points (eqs i) L) → markedPoints p L,
        Function.Surjective chart) :
    ∃ b : I → ℕ → ℕ,
      (∀ i e, 1 ≤ e → e ≤ degree → Tree (cutRanked (eqs i) e) (b i e)) ∧
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = f i) ∧ g ≫ q = p ∧ IsIso g ∧
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L ≤ degree →
        Finite (markedPoints q L) ∧ Nat.card (markedPoints q L) ≤ ∑ i, degreeMaximum degree (b i) := by
  obtain ⟨b,tree,count⟩ := atlasCutCharts eqs degree good solvers refs ext model
  refine ⟨b,tree,?_⟩
  obtain ⟨g,hg,base,iso⟩ := recognize_hilbert_atlas U p q refs f mapBase c one solve
    correct valid orbit D ok interp
  refine ⟨g,hg,base,iso,?_⟩
  intro L _ _ _ hL
  obtain ⟨chart,surj⟩ := cover L hL
  exact hilbert_points_bound g base (count L hL chart surj)

#print axioms recognize_cut_count
end Q473Plus.Effect.Payload
