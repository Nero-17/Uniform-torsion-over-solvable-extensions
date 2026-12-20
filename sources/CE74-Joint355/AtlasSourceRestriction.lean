import AtlasSourceShrinkPair
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5000
variable {K : Type} [Field K]

noncomputable def sourceRestriction {B X : Scheme.{0}} (p : X ⟶ B) (t : B ⟶ Spec (CommRingCat.of K))
    (U : B.Opens) : GeometricFamily K :=
  ⟨pullback p U.ι, U.toScheme, pullback.snd p U.ι, U.ι ≫ t, Set.univ, Set.univ⟩

theorem sourceCommonRestriction (A : GeometricFamily K) {H D : Scheme.{0}}
    (q : H ⟶ A.B) (d : D ⟶ A.B)
    (i : D ⟶ A.X) (j : D ⟶ H) [IsOpenImmersion i] [IsOpenImmersion j]
    (e : i ≫ A.π = d) (h : j ≫ q = d) (U : A.B.Opens)
    [Nonempty U] [IsDominant d] [GeometricallyIntegral A.t] :
    let F := sourceRestriction d A.t U
    let M := sourceRestriction q A.t U
    Nonempty F.X ∧ GeometricallyIntegral M.t ∧
    ∃ (l : F.X ⟶ A.X) (r : F.X ⟶ M.X),
      IsOpenImmersion l ∧ IsOpenImmersion r ∧
      l ≫ A.π = F.π ≫ U.ι ∧ r ≫ M.π = F.π := by
  intro F M
  obtain ⟨b⟩ := ‹Nonempty U›
  obtain ⟨_,hb,x,hx⟩ := d.denseRange.inter_open_nonempty _ U.isOpen ⟨b.val,b.property⟩
  have hxU : d x ∈ U := hx.symm ▸ hb
  let V := d ⁻¹ᵁ U
  let l := pullback.lift V.ι (d ∣_ U) (show V.ι ≫ d = (d ∣_ U) ≫ U.ι by simp [V])
  exact ⟨⟨l ⟨x,hxU⟩⟩, sourceShrinkIntegral A.t U.ι, sourceShrinkPair A.π q d i j e h U⟩
#print axioms sourceCommonRestriction
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
