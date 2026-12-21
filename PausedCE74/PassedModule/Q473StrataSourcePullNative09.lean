import Q473StrataOpenTransfer86
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K]
noncomputable def sourcePullNative09 (F : GeometricFamily K)
    {Y : Scheme.{0}} (i : Y ⟶ F.X) : GeometricFamily K :=
  ⟨Y,F.B,i ≫ F.π,F.t,F.base,i ⁻¹' F.total⟩

theorem sourcePullOccursNative09 (F : GeometricFamily K)
    {Y : Scheme.{0}} (i : Y ⟶ F.X) [Mono i]
    (lift : ∀ x : Spec (CommRingCat.of K) ⟶ F.X,
      ∃ y : Spec (CommRingCat.of K) ⟶ Y, y ≫ i = x) (j : ℕ) :
    (F.sourcePullNative09 i).occurs j ↔ F.occurs j := by
  constructor
  · rintro ⟨b,hb,⟨e⟩⟩
    refine ⟨b,hb,⟨⟨fun a => ⟨(e a).val ≫ i,?_,?_⟩,?_⟩⟩⟩
    · let y : Spec (CommRingCat.of K) ⟶ Y := (e a).val
      exact (Category.assoc y i F.π).trans (e a).property.1
    · exact (e a).property.2
    · intro x y h
      apply e.injective
      apply Subtype.ext
      apply (cancel_mono i).mp
      exact congrArg Subtype.val h
  · rintro ⟨b,hb,⟨e⟩⟩
    choose y hy using fun a : Fin j => lift (e a).val
    refine ⟨b,hb,⟨⟨fun a => ⟨y a,?_,?_⟩,?_⟩⟩⟩
    · change y a ≫ (i ≫ F.π) = b
      rw [← Category.assoc, hy a]
      exact (e a).property.1
    · exact (congrArg (fun z : Spec (CommRingCat.of K) ⟶ F.X =>
        z (IsLocalRing.closedPoint K) ∈ F.total) (hy a)).mpr (e a).property.2
    · intro a c he
      apply e.injective
      apply Subtype.ext
      have hval : y a = y c := congrArg Subtype.val he
      rw [← hy a, ← hy c, hval]
end Q473Plus.Effect.Payload.GeometricFamily


