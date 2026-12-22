import Q473Plus.Effect.CutCoordinates
import Q473Plus.Effect.GenericOpenMono
import Q473Plus.Effect.RatioOnModel
namespace Q473Plus.Effect.Degree
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily
open UniformBombieriLang.BirationalTypes
variable {R J : Type} [Field R] [CharZero R] (A : Set (MvPolynomial J R)) (d : ℕ)
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
theorem cut_general (refs : SchemeReferences)
    (geometry : ∀ {E : Type} [Field E] [CharZero E] [IsAlgClosed E]
      {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of E))
      [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
      [IsClosedImmersion (prod.lift t g)],
      (∃ (r : ℕ) (v : X ⟶ projective (Fin (r+1))), IsClosedImmersion (prod.lift t v)) ∧
      schnellOnModel t ∧ (∀ n m : Fin d → ℕ, ∃ M, cotangentFrames t n m M))
    (gt : ∀ {E K : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field K] [Algebra E K]
      (ι : R →+* E) (y : algebraPoints (MvPolynomial.map ι '' A) K),
      GeneralType E (IntermediateField.adjoin E (Set.range y.val))) :
    (cutFamily A d).FibreGeneralType := by
  intro E _ _ b X _ t _ _ I _ g _ U _ i eq hi dim hd hdim
  let r : R →+* E := (Spec.preimage (b ≫ (cutFamily A d).t)).hom
  letI : CharZero E := ⟨fun m n h => Nat.cast_injective (R := R)
    (r.injective (by rw [map_natCast,map_natCast]; exact h))⟩
  letI := baseField t
  obtain ⟨q,hq,hqt⟩ := generic_open_mono t U
  let f := q ≫ i ≫ cutIncl A d
  have sq : f ≫ (coefficientFamily A d).π =
      Spec.map (CommRingCat.ofHom (algebraMap E X.functionField)) ≫ b ≫ cutBase A d := by
    unfold f
    rw [Category.assoc,Category.assoc,cut_square,← Category.assoc i,eq,
      Category.assoc,← Category.assoc q,hqt]
  obtain ⟨ι,a,z,ho,he,hz⟩ := cut_coordinates A d (b ≫ cutBase A d) f sq
    (cut_mem A d (i (q (IsLocalRing.closedPoint X.functionField))))
    (fun u v => cut_joint A d b i (U.ι ≫ t) eq q hqt u v)
  obtain ⟨proj,schnell,bundles⟩ := geometry t g
  have sep : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from t]
    infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace t
  let C := X.affineCover.finiteSubcover
  have aff (j : C.I₀) : IsAffineOpen (C.f j).opensRange := by
    have : IsAffine (C.X j) := by
      unfold C
      erw [X.affineCover.finiteSubcover_X j]
      apply Scheme.isAffine_affineCover
    exact isAffineOpen_opensRange _
  exact coefficient_ratio_on_model t refs proj (fun j => (C.f j).opensRange) aff
    C.iSup_opensRange schnell bundles hd hdim ι a A (gt ι) z ho he hz
#print axioms cut_general
end Q473Plus.Effect.Degree
