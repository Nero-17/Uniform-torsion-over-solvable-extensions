import Q473Plus.Effect.OpenPiece
import Q473Plus.Effect.BaseChangeRank
import Q473Plus.Effect.RestrictedDrop
import Q473Plus.Effect.SmoothImage
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (F : GeometricFamily K)

noncomputable def overHitComplement (U : F.X.Opens) (V : F.B.Opens) : GeometricFamily K :=
  ({F with base := (V : Set F.B), total := (U : Set F.X)ᶜ} : GeometricFamily K).closedOverOpen
    V.isOpen U.isOpen.isClosed_compl

theorem threePieceSamples (U : F.X.Opens) (V : F.B.Opens) (k : ℕ) (hk : F.occurs k) :
    (F.closedRebase ⟨(V : Set F.B)ᶜ,V.isOpen.isClosed_compl⟩).occurs k ∨
    ∃ p q : ℕ, p + q = k ∧ (F.openPiece U).occurs p ∧ (F.overHitComplement U V).occurs q := by
  classical
  obtain ⟨b,hb,⟨e⟩⟩ := hk
  by_cases hit : b (IsLocalRing.closedPoint K) ∈ V
  · right
    let S := Finset.univ.filter (fun i : Fin k => (e i).val (IsLocalRing.closedPoint K) ∈ U)
    refine ⟨S.card,Sᶜ.card,by simp,F.sample_openPiece U hb e S ?_,?_⟩
    · exact fun i hi => (Finset.mem_filter.mp hi).2
    let G : GeometricFamily K := {F with base := (V : Set F.B), total := (U : Set F.X)ᶜ}
    have valid : G.valid b := ⟨hb.1,hit⟩
    obtain ⟨c,_,hc,⟨g⟩⟩ := G.closedOverOpen_points V.isOpen U.isOpen.isClosed_compl valid
    let h : ↥(Sᶜ : Finset (Fin k)) → G.points b := fun i =>
      ⟨(e i.val).val,(e i.val).property.1,fun inside =>
        Finset.mem_compl.mp i.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside⟩)⟩
    have inj : Function.Injective h := by
      intro i j eq
      exact Subtype.ext (e.injective (Subtype.ext (congrArg (fun z : G.points b => z.val) eq)))
    exact (F.overHitComplement U V).sample hc Sᶜ (g ∘ h) (g.injective.comp inj)
  · exact Or.inl (F.closedRebaseOccurs _ hb hit e)

theorem smoothThreePieces [CharZero K] [IsIntegral F.X] [IsIntegral F.B]
    [IsDominant F.π] [LocallyOfFinitePresentation F.π] {d r : ℕ}
    (dim : topologicalKrullDim F.B ≤ d)
    (irr : ∀ b, IrreducibleSpace ↥(F.π ⁻¹' {b}))
    (fib : ∀ b, topologicalKrullDim ↥(F.π ⁻¹' {b}) ≤ r) :
    ∃ (U : F.X.Opens) (V : F.B.Opens), Dense (U : Set F.X) ∧ Dense (V : Set F.B) ∧
      Smooth (F.openPiece U).π ∧ (V : Set F.B) = F.π '' (U : Set F.X) ∧
      topologicalKrullDim (F.closedRebase ⟨(V : Set F.B)ᶜ,V.isOpen.isClosed_compl⟩).B < d ∧
      (∀ b, topologicalKrullDim ↥((F.overHitComplement U V).π ⁻¹' {b}) < r) ∧
      ∀ k, F.occurs k →
      (F.closedRebase ⟨(V : Set F.B)ᶜ,V.isOpen.isClosed_compl⟩).occurs k ∨
      ∃ p q : ℕ, p + q = k ∧ (F.openPiece U).occurs p ∧ (F.overHitComplement U V).occurs q := by
  obtain ⟨hd,hs⟩ := denseSmoothRestriction F.π F.t
  obtain ⟨op,de,_,drop⟩ := smoothBaseDrop F.π F.t dim
  let V : F.B.Opens := ⟨_,op⟩
  refine ⟨F.π.smoothLocus,V,hd,de,hs,rfl,
    lt_of_le_of_lt (F.closedRebaseDim _) drop,?_,F.threePieceSamples _ _⟩
  exact F.restricted_complement_fibres_lt op F.π.smoothLocus.isOpen (Set.Subset.refl _)
    (fun b _ => irr b) (fun b _ => fib b)
#print axioms smoothThreePieces
end Q473Plus.Effect.Payload.GeometricFamily
