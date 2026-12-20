import Q473Plus.Effect.LefschetzQuery
import AtlasVojta20Cut
import Q473Plus.Effect.ChartReturn
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {K I Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem rationalEval (x : I → K) :
    evalPoint K (algebraMap K Ω ∘ x) = evalPoint K x := by
  have he : (Algebra.ofId K Ω).comp (aeval x) = aeval (algebraMap K Ω ∘ x) := by
    ext i
    simp
  apply PrimeSpectrum.ext
  ext p
  change aeval (algebraMap K Ω ∘ x) p = 0 ↔ aeval x p = 0
  rw [← he,AlgHom.comp_apply]
  exact map_eq_zero_iff _ (Algebra.ofId K Ω).injective

theorem rationalTransfer [Finite I] [IsAlgClosed Ω] (L : Type) [Field L] [Algebra K L]
    [IsAlgClosed L] (q : Query K I) (x : I → K) :
    holds id q (algebraMap K Ω ∘ x) ↔ holds id q (algebraMap K L ∘ x) := by
  obtain ⟨s,_,h⟩ := represented_query id q
  rw [h Ω,h L,rationalEval,rationalEval]
#print axioms rationalTransfer
end Q473Plus.Effect.Atlas.Query
