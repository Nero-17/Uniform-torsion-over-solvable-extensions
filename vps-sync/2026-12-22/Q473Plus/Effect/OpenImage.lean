import Q473Plus.Effect.OpenPiece
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (F : GeometricFamily K) (U : F.X.Opens)
  (V : F.B.Opens) (e : U ≤ F.π ⁻¹ᵁ V)

noncomputable def openImage : GeometricFamily K where
  X := U.toScheme
  B := V.toScheme
  π := F.π.resLE V U e
  t := V.ι ≫ F.t
  base := V.ι ⁻¹' F.base
  total := U.ι ⁻¹' F.total

theorem occurs_openImage {k : ℕ} (hk : 0 < k) (h : (F.openPiece U).occurs k) :
    (F.openImage U V e).occurs k := by
  obtain ⟨b,hb,⟨f⟩⟩ := h
  let x : Fin k → (Spec (CommRingCat.of K) ⟶ U.toScheme) := fun i => (f i).val
  have fac (i : Fin k) : (x i ≫ F.π.resLE V U e) ≫ V.ι = b := by
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι]
    exact (f i).property.1
  let c := x ⟨0,hk⟩ ≫ F.π.resLE V U e
  have hc : c ≫ V.ι = b := fac _
  refine ⟨c,⟨?_,?_⟩,⟨⟨fun i => ⟨x i,?_,(f i).property.2⟩,?_⟩⟩⟩
  · change c ≫ V.ι ≫ F.t = _
    rw [← Category.assoc,hc]
    exact hb.1
  · change (c ≫ V.ι) (IsLocalRing.closedPoint K) ∈ F.base
    rw [hc]
    exact hb.2
  · exact (cancel_mono V.ι).mp ((fac i).trans hc.symm)
  · intro i j hij
    have he := congrArg (fun z : (F.openImage U V e).points c => z.val) hij
    exact f.injective (Subtype.ext he)
end Q473Plus.Effect.Payload.GeometricFamily
