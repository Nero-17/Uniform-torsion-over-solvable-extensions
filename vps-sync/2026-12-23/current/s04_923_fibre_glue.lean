import s04_923_chart_eval
import s04_923_chart_union
import s04_923_zero_dim_finrank

namespace Q473.CE74.FibreGlue923

open ChartEval923

theorem glued_bound {R K ι : Type*} [CommRing R] [Field K] [Fintype ι]
    (b : R →+* K) {σ : ι → Type*} [∀ i, Finite (σ i)]
    (I : ∀ i, Ideal (MvPolynomial (σ i) R))
    (dim : ∀ i, Ring.KrullDimLE 0 (MvPolynomial (σ i) K ⧸ J b I i))
    (S : Setoid (Σ i, U b I i)) :
    Finite (Quotient S) ∧ Nat.card (Quotient S) ≤
      ∑ i, Module.finrank K (MvPolynomial (σ i) K ⧸ J b I i) := by
  classical
  let q : ∀ i, U b I i → Quotient S := fun i x => Quotient.mk S ⟨i, x⟩
  let D : ι → Set (Quotient S) := fun i => Set.range (q i)
  have cover : ∀ z : Quotient S, ∃ i, z ∈ D i := by
    intro z
    refine Quotient.inductionOn z ?_
    rintro ⟨i, x⟩
    exact ⟨i, x, rfl⟩
  have lift (i : ι) (z : D i) : ∃ x, q i x = z.val := z.property
  choose rep hrep using lift
  have inj (i : ι) : Function.Injective (rep i) := by
    intro x y h
    apply Subtype.ext
    exact (hrep i x).symm.trans ((congrArg (q i) h).trans (hrep i y))
  letI : ∀ i, Module.Finite K (MvPolynomial (σ i) K ⧸ J b I i) :=
    fun i => PointBound923.finiteDimensional_quotient_of_krullDimLE_zero
      (J b I i) (dim i)
  exact Q473.S04_923_ChartUnion.finite_of_chart_cover (K := K) D cover
    (fun i => MvPolynomial (σ i) K ⧸ J b I i)
    (fun i => (Function.Embedding.mk (rep i) (inj i)).trans (chartEmbedding b I i))

end Q473.CE74.FibreGlue923
#print axioms Q473.CE74.FibreGlue923.glued_bound
