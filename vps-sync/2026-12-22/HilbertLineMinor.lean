import HilbertConcreteParam
import HilbertGlobalImage

namespace Q473Plus.Effect.Payload.HilbertParameterCode
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {K L : Type} [Field K] [Field L] [Algebra K L] {X P : Scheme.{0}}
    {p : X ⟶ Spec (.of K)} {m : ℕ}
    (U : X.OpenCover.{0}) (g : X ⟶ P) (hg : Mono (prod.lift p g))
    (v : markedPoints p L → Fin m → L) (j : markedPoints p L → Fin m)
    (hj : ∀ y, v y (j y) ≠ 0)
    (realize : Submodule L (Fin m → L) → Option (Spec (.of L) ⟶ P))
    (geom : ∀ y, realize (Submodule.span L {v y}) = some (y.val ≫ g))

theorem ofLines_minor
    (faithful : ∀ a b : Fin m → L, ∀ z : Spec (.of L) ⟶ P,
      realize (Submodule.span L {a}) = some z →
      realize (Submodule.span L {b}) = some z →
      Submodule.span L {a} = Submodule.span L {b})
    (x : Fin m → L) (y : markedPoints p L)
    (h : (ofLines U g hg v j hj realize geom).decode x = some (y.val ≫ g)) :
    ∀ i k, v y i * x k = x i * v y k := by
  have mem : x ∈ Submodule.span L {v y} := by
    rw [← faithful x (v y) _ h (geom y)]
    exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp mem
  intro i k
  rw [← ht]
  change v y i * (t * v y k) = t * v y i * v y k
  rw [mul_left_comm, mul_assoc]

theorem ofLines_image
    (faithful : ∀ a b : Fin m → L, ∀ z : Spec (.of L) ⟶ P,
      realize (Submodule.span L {a}) = some z →
      realize (Submodule.span L {b}) = some z →
      Submodule.span L {a} = Submodule.span L {b})
    {test : (Fin m → L) → Prop}
    (inverse : ∀ x, test x → ∃ a : hilbertChartPoints U p L,
      realize (Submodule.span L {x}) = some (a.2.val ≫ U.f a.1 ≫ g))
    (pivot : ∀ x, test x → ∀ y : markedPoints p L,
      realize (Submodule.span L {x}) = some (y.val ≫ g) → x (j y) = 1) :
    ∀ x, test x → ∃ y, (ofLines U g hg v j hj realize geom).encode y = x := by
  exact (ofLines U g hg v j hj realize geom).image_of_chart_inverse inverse
    (fun x _ y h => ofLines_minor U g hg v j hj realize geom faithful x y h) pivot

end Q473Plus.Effect.Payload.HilbertParameterCode
