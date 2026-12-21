import Legendre473AdditionFieldAtlas
import Legendre473ProductOpenPoint

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry SumOverlap
open scoped Classical
set_option backward.isDefEq.respectTransparency false

def productAtlasOpen473 (i : Bool × Bool) : pairOpenSource.left.Opens :=
  productChart473 (legendreIn i.1).opensRange (legendreIn i.2).opensRange

theorem legendreChartHit473 {K : Type} [Field K] [Algebra ℚ K]
    (p : Option (FinitePoint K)) :
    ∃ b : Bool, (fieldPoint p).left (default : PrimeSpectrum K) ∈
      (legendreIn b).opensRange := by
  cases p with
  | none =>
    refine ⟨true, ?_⟩
    change _ ∈ Set.range (legendreIn true)
    exact ⟨(Spec.map (CommRingCat.ofHom (infinityEval K).toRingHom))
      (default : PrimeSpectrum K), rfl⟩
  | some p =>
    refine ⟨false, ?_⟩
    change _ ∈ Set.range (legendreIn false)
    exact ⟨(Spec.map (CommRingCat.ofHom ((finiteEquiv K).symm p).toRingHom))
      (default : PrimeSpectrum K), rfl⟩

theorem productFieldAtlasLift473 (K : Type) [Field K] [Algebra ℚ K] [CharZero K]
    (p q : Option (FinitePoint K)) :
    ∃ i : Bool × Bool, ∃! a : (fieldSource K).left ⟶ (productAtlasOpen473 i).toScheme,
      a ≫ (productAtlasOpen473 i).ι = (prod.lift (fieldPoint p) (fieldPoint q)).left := by
  obtain ⟨b,hb⟩ := legendreChartHit473 p
  obtain ⟨c,hc⟩ := legendreChartHit473 q
  obtain ⟨a,ha⟩ := product_chart_field_lift (legendreIn b).opensRange
    (legendreIn c).opensRange (fieldPoint p) (fieldPoint q) hb hc
  refine ⟨(b,c),a.left,ha,?_⟩
  intro v hv
  exact (cancel_mono (productAtlasOpen473 (b,c)).ι).mp (hv.trans ha.symm)

theorem uniqueAdditionProductAtlas473
    (charts : ∀ i, addition_chart_value (productAtlasOpen473 i)) :
    ∃! plus : pairOpenSource ⟶ fieldTarget, ActualPairAddition plus := by
  refine unique_addition_from_pair_hits productAtlasOpen473 ?_ charts
  intro L _ _ _ p q
  obtain ⟨i,a,ha,_⟩ := productFieldAtlasLift473 L p q
  let z : (fieldSource L).left := IsLocalRing.closedPoint L
  refine ⟨i,z,?_⟩
  rw [← ha]
  exact (a z).property

end Q473.Legendre473
