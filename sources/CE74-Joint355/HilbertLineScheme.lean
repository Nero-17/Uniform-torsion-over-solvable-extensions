import HilbertConcreteParam
import Mathlib.Algebra.MvPolynomial.Eval

namespace Q473Plus.Effect.Payload.HilbertParameterCode
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {K L : Type} [Field K] [Field L] [Algebra K L] {X P : Scheme.{0}}
    {p : X ⟶ Spec (.of K)} {m : ℕ}

noncomputable def pivotPoint (K : Type) [Field K] [Algebra K L]
    (j : Fin m) (v : Fin m → L) :
    Spec (.of L) ⟶ Spec (.of (MvPolynomial {i : Fin m // i ≠ j} K)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap K L)
    (fun i : {i : Fin m // i ≠ j} => v i.val / v j)))

theorem pivotPoint_scale (j : Fin m) (v : Fin m → L) (t : L) (ht : t ≠ 0) :
    pivotPoint K j (fun i => v i * t) = pivotPoint K j v := by
  unfold pivotPoint
  simp only [mul_div_mul_right _ _ ht]

/-- A common affine chart, with its map to the ambient parameter scheme. -/
noncomputable def ofPivot (U : X.OpenCover.{0}) (g : X ⟶ P)
    (hg : Mono (prod.lift p g)) (j : Fin m)
    (chart : Spec (.of (MvPolynomial {i : Fin m // i ≠ j} K)) ⟶ P)
    (v : markedPoints p L → Fin m → L) (hj : ∀ x, v x j ≠ 0)
    (geom : ∀ x, pivotPoint K j (v x) ≫ chart = x.val ≫ g) :
    HilbertParameterCode U p L m where
  P := P
  g := g
  mono := hg
  homogeneous := v
  pivot := fun _ => j
  nonzero := hj
  decode := fun z => some (pivotPoint K j z ≫ chart)
  evaluate := by
    intro x t ht
    rw [pivotPoint_scale j (v x) t ht, geom x]

end Q473Plus.Effect.Payload.HilbertParameterCode
