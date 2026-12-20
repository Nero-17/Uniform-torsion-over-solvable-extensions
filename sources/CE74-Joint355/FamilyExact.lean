import TrialProduct
import Q473Plus.Effect.OpenChart

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry GeometricFamily
noncomputable section
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {X B : Scheme.{0}}

def exactCurveCut (j : Spec (CommRingCat.of R) ⟶ X) (w s : R) : Set X :=
  (j '' (PrimeSpectrum.basicOpen (w * s) : Set (PrimeSpectrum R)))ᶜ

theorem exact_curve_cut [IsDomain R] [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of K))
    (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
    (base : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (w s : R) (hw : w ≠ 0) (hs : s ≠ 0)
    (zero : ∀ v : R →ₐ[K] K, v w ≠ 0 → v s = 0) :
    IsClosed (exactCurveCut j w s) ∧ genericPoint X ∉ exactCurveCut j w s ∧
    ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ →
      y (IsLocalRing.closedPoint K) ∈ exactCurveCut j w s := by
  have op := patch_open j (w * s)
  have ne : (patchOpen j (w * s)).Nonempty := by
    let p : PrimeSpectrum R := ⟨⊥, inferInstance⟩
    have hp : p ∈ PrimeSpectrum.basicOpen (w * s) := by
      change w * s ∉ (⊥ : Ideal R)
      simpa using mul_ne_zero hw hs
    exact ⟨j p,p,hp,rfl⟩
  refine ⟨op.isClosed_compl,?_,?_⟩
  · have h : genericPoint X ∈ patchOpen j (w * s) :=
      ((genericPoint_spec X).mem_open_set_iff op).mpr (by simpa using ne)
    exact fun miss => miss h
  intro y hy hit
  have hy' : y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K K)) := by
    rw [hy]
    exact (Spec.map_id _).symm
  obtain ⟨v,_,hv⟩ := patch_factor π j base y hy' (w * s) hit
  rw [map_mul] at hv
  exact (right_ne_zero_of_mul hv) (zero v (left_ne_zero_of_mul hv))

theorem exact_curve_family_bound [IsDomain R] [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of K)) [IsProper π]
    (t : B ⟶ Spec (CommRingCat.of K)) (dim : topologicalKrullDim X = 1)
    (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
    (base : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (w s : R) (hw : w ≠ 0) (hs : s ≠ 0)
    (zero : ∀ v : R →ₐ[K] K, v w ≠ 0 → v s = 0) :
    IsClosed (exactCurveCut j w s) ∧ genericPoint X ∉ exactCurveCut j w s ∧
    (exactCurveCut j w s).Finite ∧
    Degree.familyBound (wholeCurveProduct π t) (exactCurveCut j w s).ncard := by
  obtain ⟨cl,miss,cover⟩ := exact_curve_cut π j base w s hw hs zero
  have ne : (exactCurveCut j w s)ᶜ.Nonempty := ⟨genericPoint X,miss⟩
  exact ⟨cl,miss,curve_closed_finite π dim _ cl ne,
    whole_curve_product_bound π t dim _ cl ne cover le_rfl⟩

end
end Q473Plus.Effect.Payload

