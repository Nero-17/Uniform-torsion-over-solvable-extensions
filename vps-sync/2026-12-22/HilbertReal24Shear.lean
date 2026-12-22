import HilbertReal24ByComponent
import HilbertInverse

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem inverse24_by_component {K : Type} [Field K] [CharZero K]
    {X S : Scheme.{0}} (h : X ⟶ S) (s : S ⟶ Spec (.of K))
    (a : pullback h h ⟶ X) (ha : a ≫ h = pullback.fst h h ≫ h)
    (e : S ⟶ X) (he : e ≫ h = 𝟙 S)
    [IsSeparated (pullback.fst h h ≫ h ≫ s)]
    [QuasiCompact (pullback.fst h h ≫ h ≫ s)] [Smooth (pullback.fst h h ≫ h ≫ s)]
    [UniversallyClosed (hilbertShear h a ha)]
    (refs : SchemeCitations) (U : (pullback h h).OpenCover.{0})
    [∀ i, IrreducibleSpace (U.X i)]
    (bij : ∀ i, Function.Bijective (pullback.snd (hilbertShear h a ha) (U.f i)))
    (laws : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S),
      Laws a ha e he b)
    (inverse : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S)
      (x : Point h b), ∃ y : Point h b, HilbertGroup.sum a ha x y = unitPoint e he b) :
    ∃ n : X ⟶ X, ∃ hn : n ≫ h = h,
      pullback.lift (𝟙 X) n ((Category.id_comp h).trans hn.symm) ≫ a = h ≫ e := by
  let π := pullback.fst h h ≫ h ≫ s
  have base : hilbertShear h a ha ≫ π = π := by
    unfold π
    rw [← Category.assoc, hilbertShear_fst]
  obtain ⟨sep,qc,ft⟩ := hilbert_map_properties π π _ base
  have sm : Smooth (hilbertShear h a ha ≫ π) := by rw [base]; infer_instance
  have iso : IsIso (hilbertShear h a ha) := by
    apply graph24_by_component (hilbertShear h a ha) π refs U bij
    intro L _ _ _ t _
    exact shear_unique_lift a ha e he (hilbertShear h a ha)
      (hilbertShear_fst h a ha) (hilbertShear_snd h a ha) t (laws L) (inverse L)
  exact ⟨hilbertNeg h a ha e he, hilbertNeg_over h a ha e he,
    hilbert_add_neg h a ha e he⟩

end Q473Plus.Effect.Payload.HilbertGroup
