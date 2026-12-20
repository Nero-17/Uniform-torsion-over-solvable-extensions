import Legendre473BaseRange
import Legendre473BaseDisjoint
import Legendre473BaseAffine

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry

def fieldSource (K : Type) [Field K] [Algebra ℚ K] : Over (Spec (.of ℚ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ K)))

def fieldTarget : Over (Spec (.of ℚ)) := Over.mk legendreToBase

variable {K : Type} [Field K] [Algebra ℚ K]

def fieldChart {b : Bool} (f : Chart b →ₐ[ℚ] K) : fieldSource K ⟶ fieldTarget :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ legendreIn b) (by
    change (_ ≫ legendreIn b) ≫ legendreToBase =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ K))
    rw [Category.assoc, legendreIn_toBase, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact f.commutes)

def fieldPoint : Option (FinitePoint K) → (fieldSource K ⟶ fieldTarget)
  | none => fieldChart (infinityEval K)
  | some p => fieldChart ((finiteEquiv K).symm p)

theorem fieldPoint_bijective : Function.Bijective (fieldPoint (K := K)) := by
  constructor
  · rintro (_ | a) (_ | b) h
    · rfl
    · exact (legendre_field_disjoint ((finiteEquiv K).symm b)
        (congrArg (fun z : fieldSource K ⟶ fieldTarget => z.left) h.symm)).elim
    · exact (legendre_field_disjoint ((finiteEquiv K).symm a)
        (congrArg (fun z : fieldSource K ⟶ fieldTarget => z.left) h)).elim
    · exact congrArg some ((finiteEquiv K).symm.injective
        (chartSection_injective (K := K) false
          (congrArg (fun z : fieldSource K ⟶ fieldTarget => z.left) h)))
  · intro z
    rcases legendre_field_range (K := K) z.left (Over.w z) with h | ⟨f,h⟩
    · refine ⟨none, ?_⟩
      ext1
      exact h.symm
    · refine ⟨some (finiteEquiv K f), ?_⟩
      rw [fieldPoint, Equiv.symm_apply_apply]
      ext1
      exact h.symm

def fieldPointEquiv (K : Type) [Field K] [Algebra ℚ K] :
    Option (FinitePoint K) ≃ (fieldSource K ⟶ fieldTarget) :=
  Equiv.ofBijective fieldPoint fieldPoint_bijective

end Q473.Legendre473
