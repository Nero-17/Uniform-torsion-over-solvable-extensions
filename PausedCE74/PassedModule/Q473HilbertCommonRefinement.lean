import Q473HilbertGluedConesUnique
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000

attribute [local instance] HilbertSharedAtlas.ag HilbertSharedAtlas.mod HilbertSharedAtlas.fd
theorem hilbertCommonRefinement473 {K L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Encodable K] [DecidableEq K] [Field L] [IsAlgClosed L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n r : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    [Encodable (PresentationCode K n)] (fallback : PresentationCode K n)
    (k i : ℕ)
    (hit : scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit
      (decodeAtlas1113 fallback) k = Option.some i)
    (cones : HilbertEmbeddedCones (L := L) H u U p families r valid orbit
      (decodeAtlas1113 fallback i))
    (zero : Y ⟶ E) (hz : zero ≫ u = 𝟙 Y)
    (compat : ∀ j l, pullback.fst (U.f j) (U.f l) ≫ H.maps U p families j =
      pullback.snd (U.f j) (U.f l) ≫ H.maps U p families l)
    (B C : X.OpenCover.{0}) (other : ∀ j, H.Family (B.f j ≫ p))
    (compatB : ∀ j l, pullback.fst (B.f j) (B.f l) ≫ H.maps B p other j =
      pullback.snd (B.f j) (B.f l) ≫ H.maps B p other l)
    (left : C.I₀ → U.I₀) (right : C.I₀ → B.I₀)
    (a : ∀ j, C.X j ⟶ U.X (left j)) (b : ∀ j, C.X j ⟶ B.X (right j))
    (ha : ∀ j, a j ≫ U.f (left j) = C.f j)
    (hb : ∀ j, b j ≫ B.f (right j) = C.f j)
    (agree : ∀ j, a j ≫ H.maps U p families (left j) =
      b j ≫ H.maps B p other (right j)) :
    ∃ w : HilbertSharedAtlas (L := L) H u U p families r valid orbit
        (decodeAtlas1113 fallback i),
      (∀ j, B.f j ≫ w.g = H.maps B p other j) ∧
      (∀ g : X ⟶ Y, (∀ j, B.f j ≫ g = H.maps B p other j) → g = w.g) ∧
      ∀ z : {x : Fin n → L // Query.holds (id : K → K) valid x},
        ∃! y : markedPoints q L,
          (∃ a : hilbertChartPoints U p L, H.classify _ (H.fibre (families a.1) a.2) = y) ∧
          ∃ b, w.encode _ (pullback.fst u y.val) (pullback.snd u y.val) b = z.val := by
  obtain ⟨w,hw⟩ := hilbertGluedConesUnique473 H u U p families α field rep valid orbit
    fallback k i hit cones zero hz compat
  have uniq (g : X ⟶ Y) (hg : ∀ j, B.f j ≫ g = H.maps B p other j) : g = w.g := by
    apply C.hom_ext
    intro j
    calc
      C.f j ≫ g = b j ≫ H.maps B p other (right j) := by
        rw [← hb j, Category.assoc, hg]
      _ = a j ≫ H.maps U p families (left j) := (agree j).symm
      _ = C.f j ≫ w.g := by rw [← ha j, Category.assoc, w.restrict]
  obtain ⟨g,⟨hg,_⟩,_⟩ := hilbert_glue_over B p q (H.maps B p other)
    compatB (H.maps_base B p other)
  refine ⟨w,?_,uniq,hw⟩
  rw [← uniq g hg]
  exact hg

#print axioms hilbertCommonRefinement473
end Q473Plus.Effect.Payload
