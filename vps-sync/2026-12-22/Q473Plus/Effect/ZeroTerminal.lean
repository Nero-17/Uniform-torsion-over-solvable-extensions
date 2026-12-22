import Mathlib
import Q473Plus.Effect.RealizedPower

namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {K : Type} [Field K]

theorem points_subsingleton_smooth_zero (F : GeometricFamily K)
    [SmoothOfRelativeDimension 0 F.π] [GeometricallyIntegral F.π]
    (b : Spec (CommRingCat.of K) ⟶ F.B) : Subsingleton (F.points b) := by
  have : Etale F.π := (Etale.iff_smoothOfRelativeDimension_zero _).mpr inferInstance
  have : LocallyQuasiFinite F.π := by
    constructor
    intro U hU V hV e
    have he := F.π.etale_appLE hU hV e
    unfold RingHom.Etale at he
    unfold RingHom.QuasiFinite
    letI := (F.π.appLE U V e).hom.toAlgebra
    exact inferInstance
  have : IsIntegral (pullback F.π b) :=
    GeometricallyIntegral.geometrically_isIntegral b _ _ (.of_hasPullback _ _)
  have : IsLocallyArtinian (pullback F.π b) :=
    IsLocallyArtinian.of_locallyQuasiFinite (pullback.snd F.π b)
  have : Subsingleton ↥(pullback F.π b) :=
    Set.subsingleton_univ_iff.mp (isPreconnected_univ.isDiscrete_iff_subsingleton.mp
      (isDiscrete_univ_iff.mpr inferInstance))
  let s (x : F.points b) := pullback.lift x.val (𝟙 _) (x.property.1.trans (Category.id_comp _).symm)
  constructor
  intro x y
  have : IsDominant (s x) := by
    rw [isDominant_iff]
    exact (show Function.Surjective (s x) from fun _ =>
      ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩).denseRange
  have hi : pullback.snd F.π b ≫ s x = 𝟙 _ := by
    apply ext_of_isDominant (s x)
    simp [s]
  have hs : s y = s x := by
    calc
      s y = s y ≫ (pullback.snd F.π b ≫ s x) := by rw [hi, Category.comp_id]
      _ = s x := by simp [s]
  exact Subtype.ext (by simpa [s] using congrArg (fun z => z ≫ pullback.fst F.π b) hs.symm)

theorem Ranked.realized_zero_one (d : Ranked K)
    [SmoothOfRelativeDimension 0 d.family.π] [GeometricallyIntegral d.family.π] :
    Ranked.realizedStep (fun _ : Ranked K => True) ⟨d,trivial⟩ (.terminal 1) := by
  refine Or.inr (Or.inr ?_)
  intro b _
  have := points_subsingleton_smooth_zero d.family b
  exact ⟨inferInstance, Finite.card_le_one_iff_subsingleton.mpr inferInstance⟩
#print axioms points_subsingleton_smooth_zero
#print axioms Ranked.realized_zero_one
end Q473Plus.Effect.Payload.GeometricFamily
