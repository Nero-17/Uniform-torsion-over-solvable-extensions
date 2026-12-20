import HilbertParameterCode
import Mathlib.LinearAlgebra.Span.Basic

namespace Q473Plus.Effect.Payload.HilbertParameterCode
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {K L : Type} [Field K] [Field L] [Algebra K L] {X P : Scheme.{0}}
    {p : X ⟶ Spec (.of K)} {m : ℕ}

/-- Decode by the line in the coordinate space. The geometric realization
only has to agree at the given representatives. -/
noncomputable def ofLines (U : X.OpenCover.{0}) (g : X ⟶ P)
    (hg : Mono (prod.lift p g))
    (v : markedPoints p L → Fin m → L) (j : markedPoints p L → Fin m)
    (hj : ∀ x, v x (j x) ≠ 0)
    (realize : Submodule L (Fin m → L) → Option (Spec (.of L) ⟶ P))
    (geom : ∀ x, realize (Submodule.span L {v x}) = some (x.val ≫ g)) :
    HilbertParameterCode U p L m where
  P := P
  g := g
  mono := hg
  homogeneous := v
  pivot := j
  nonzero := hj
  decode := fun z => realize (Submodule.span L {z})
  evaluate := by
    intro x t ht
    have h : (fun i => v x i * t) = t • v x := by
      funext i
      exact mul_comm _ _
    rw [h, show Submodule.span L {t • v x} = Submodule.span L {v x} from ?_]
    · exact geom x
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro z (rfl : z = t • v x)
      exact Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton _))
    · apply Submodule.span_le.mpr
      rintro z (rfl : z = v x)
      have hm : t • v x ∈ Submodule.span L {t • v x} :=
        Submodule.subset_span (Set.mem_singleton _)
      have hmem := (Submodule.span L {t • v x}).smul_mem t⁻¹ hm
      rw [inv_smul_smul₀ ht] at hmem
      exact hmem

end Q473Plus.Effect.Payload.HilbertParameterCode
