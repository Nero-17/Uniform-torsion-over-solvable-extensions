import SearchExtend19
import Mathlib.RingTheory.AdjoinRoot

namespace Q473Plus.Effect.FiniteProof.Extend19
variable {K L ι : Type} [Field K] [Field L] [Algebra K L]

noncomputable def rootEmbedding (p : Polynomial K) (r : L)
    (h : p.eval₂ (algebraMap K L) r = 0) : AdjoinRoot p →ₐ[K] L :=
  AdjoinRoot.liftAlgHom p (Algebra.ofId K L) r h

theorem recover (p : Polynomial K) (r : L)
    (h : p.eval₂ (algebraMap K L) r = 0) (x y : ι → K)
    (e : (fun i => rootEmbedding p r h (algebraMap K (AdjoinRoot p) (x i))) =
      (fun i => algebraMap K L (y i))) : x = y := by
  funext i
  apply (algebraMap K L).injective
  exact ((rootEmbedding p r h).commutes (x i)).symm.trans (congrFun e i)

theorem finitePresentation (p : Polynomial K) (hp : Irreducible p) :
    FiniteDimensional K (AdjoinRoot p) :=
  (AdjoinRoot.powerBasis hp.ne_zero).finite

#print axioms recover
#print axioms finitePresentation
end Q473Plus.Effect.FiniteProof.Extend19
