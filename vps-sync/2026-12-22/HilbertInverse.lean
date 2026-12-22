import HilbertShear
import HilbertShearIso
import HilbertMapProperties

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HilbertGroup

theorem hilbert_inverse_from_points {K : Type} [Field K] [CharZero K]
    {A S : Scheme.{0}} (h : A ⟶ S) (p : S ⟶ Spec (.of K))
    (a : pullback h h ⟶ A) (ha : a ≫ h = pullback.fst h h ≫ h)
    (e : S ⟶ A) (he : e ≫ h = 𝟙 S)
    [IsIntegral (pullback h h)] [IsSeparated (pullback.fst h h ≫ h ≫ p)]
    [QuasiCompact (pullback.fst h h ≫ h ≫ p)] [Smooth (pullback.fst h h ≫ h ≫ p)]
    (refs : SchemeCitations)
    (laws : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S),
      Laws a ha e he b)
    (inverse : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S)
      (x : Point h b), ∃ y : Point h b, HilbertGroup.sum a ha x y = unitPoint e he b) :
    ∃ n : A ⟶ A, ∃ hn : n ≫ h = h,
      pullback.lift (𝟙 A) n ((Category.id_comp h).trans hn.symm) ≫ a = h ≫ e := by
  let π := pullback.fst h h ≫ h ≫ p
  have base : hilbertShear h a ha ≫ π = π := by
    unfold π
    rw [← Category.assoc,hilbertShear_fst]
  obtain ⟨sep,qc,ft⟩ := hilbert_map_properties π π _ base
  letI := hilbert_shear_iso a ha e he (hilbertShear h a ha)
    (hilbertShear_fst h a ha) (hilbertShear_snd h a ha) π refs laws inverse
  exact ⟨hilbertNeg h a ha e he,hilbertNeg_over h a ha e he,hilbert_add_neg h a ha e he⟩

end Q473Plus.Effect.Payload
