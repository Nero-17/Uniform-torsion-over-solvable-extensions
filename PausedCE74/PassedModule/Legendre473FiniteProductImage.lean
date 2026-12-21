import Legendre473ProductOpenPoint

noncomputable section
namespace Q473.Legendre473.SumOverlap
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def finiteImage473 : fieldTarget.left.Opens := (legendreIn false).opensRange

def finiteProductImage473 : (fieldTarget ⨯ fieldTarget).left.Opens :=
  productChart473 finiteImage473 finiteImage473

def finiteProductIn473 := finiteProductImage473.ι

theorem finiteProductIn473_open : IsOpenImmersion finiteProductIn473 := by
  unfold finiteProductIn473
  infer_instance

variable {K : Type} [Field K] [Algebra ℚ K] [CharZero K]

theorem finite_chart_mem473 (f : Chart false →ₐ[ℚ] K) (t : PrimeSpectrum K) :
    (fieldChart f).left t ∈ finiteImage473 := by
  change (legendreIn false) ((Spec.map (CommRingCat.ofHom f.toRingHom)) t) ∈
    Set.range (legendreIn false)
  exact ⟨_, rfl⟩

theorem finite_pair_open_lift473 (f g : Chart false →ₐ[ℚ] K) :
    ∃ u : fieldSource K ⟶ Over.mk (finiteProductIn473 ≫ (fieldTarget ⨯ fieldTarget).hom),
      u.left ≫ finiteProductIn473 = (prod.lift (fieldChart f) (fieldChart g)).left :=
  product_chart_field_lift finiteImage473 finiteImage473 (fieldChart f) (fieldChart g)
    (finite_chart_mem473 f _) (finite_chart_mem473 g _)

theorem finite_sum_open_lift473 (f : sumPairOpen →ₐ[ℚ] K) :
    ∃ u : fieldSource K ⟶ Over.mk (finiteProductIn473 ≫ (fieldTarget ⨯ fieldTarget).hom),
      u.left ≫ finiteProductIn473 =
        (prod.lift (fieldChart (f.comp left)) (fieldChart (f.comp right))).left :=
  finite_pair_open_lift473 (f.comp left) (f.comp right)

end Q473.Legendre473.SumOverlap
