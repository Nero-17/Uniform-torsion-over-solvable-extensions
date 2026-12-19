import Q473Plus.Effect.ImageRefinement
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Module KaehlerDifferential
noncomputable section
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}
  (S : Type) [CommRing S] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
  [Algebra.FormallyEtale R S]

def etaleFrame (b : Basis (Fin n) R (KaehlerDifferential K R)) :
    Basis (Fin n) S (KaehlerDifferential K S) :=
  (b.baseChange S).map (tensorKaehlerEquivOfFormallyEtale K R S)

theorem etaleFrame_D (b : Basis (Fin n) R (KaehlerDifferential K R))
    (x : Fin n → R) (h : ∀ i, b i = D K R (x i)) (i : Fin n) :
    etaleFrame S b i = D K S (algebraMap R S (x i)) := by
  rw [etaleFrame,Basis.map_apply,Basis.baseChange_apply,h,
    ← LinearEquiv.eq_symm_apply,tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

variable (F : Type) [Field F] [Algebra K F] [Algebra S F] [IsScalarTower K S F]
  [IsFractionRing S F] [Algebra R F] [IsScalarTower K R F] [IsScalarTower R S F]

theorem etaleFrame_generic [IsFractionRing R F]
    (b : Basis (Fin n) R (KaehlerDifferential K R))
    (x : Fin n → R) (h : ∀ i, b i = D K R (x i)) :
    overlapBasis F (nonZeroDivisors S) (etaleFrame S b) = overlapBasis F (nonZeroDivisors R) b := by
  ext i
  rw [overlapBasis_D F (nonZeroDivisors S) _ _ (etaleFrame_D S b x h),
    overlapBasis_D F (nonZeroDivisors R) b x h, IsScalarTower.algebraMap_apply R S F]
theorem etaleFrame_regular [IsFractionRing R F]
    {T : Type} [CommRing T] [Algebra K T] [Algebra T S] [IsScalarTower K T S]
    [Algebra.FormallyEtale T S] [Algebra T F] [IsScalarTower K T F] [IsScalarTower T S F]
    [IsFractionRing T F]
    (b : Basis (Fin n) R (KaehlerDifferential K R)) (x : Fin n → R) (h : ∀ i, b i = D K R (x i))
    (c : Basis (Fin n) T (KaehlerDifferential K T)) (y : Fin n → T) (g : ∀ i, c i = D K T (y i)) :
    ∃ u : Sˣ, algebraMap S F (u : S) =
      (overlapBasis F (nonZeroDivisors R) b).det (overlapBasis F (nonZeroDivisors T) c) := by
  refine ⟨frameRatio (etaleFrame S b) (etaleFrame S c),?_⟩
  rw [← etaleFrame_generic S F b x h,← etaleFrame_generic S F c y g,overlap_det]
  rfl
end
end Q473Plus.Effect.Payload
