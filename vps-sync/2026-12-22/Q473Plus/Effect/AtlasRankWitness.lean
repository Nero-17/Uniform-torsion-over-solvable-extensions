import Q473Plus.Effect.AvoidProjection
import Q473Plus.Effect.ChildRank
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
variable {K : Type} [Field K] {Input : Type}
  (root : Ranked K)
  (stage : ∀ a : Ranked K, ∀ n : ℕ, Input → Stage a n)
  (valid : Ranked K → ℕ → Input → Bool)
  (sound : ∀ a n u, valid a n u = true → (stage a n u).Valid)
variable (checks : ∀ a : Subtype (generated root (geometricChild stage valid sound)),
    Option (ProjectionPacket (generated root (geometricChild stage valid sound)) Input) → ∀ n, ProjectionChecks (generated root (geometricChild stage valid sound)) a n)

theorem atlas_rank_witness (a : Subtype (generated root (geometricChild stage valid sound))) (n : ℕ)
    {L I : Type} [Field L] [NumberField L] [Fintype I]
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {Y T : Scheme.{0}} [IsIntegral T]
    (j : Y ⟶ pullback (a.val.family.powers.q n ≫ a.val.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : p ≫ t = j ≫ pullback.snd _ f)
    (g : T ⟶ projective I) [IsProper t] [Smooth t] [IsClosedImmersion (prod.lift t g)]
    (empty : emptyLogReference t) (solvers : primeSolverReference)
    (citations : SchemeCitations) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim T = dim)
    (general : ∃ D, fixedCanonical t D ∧ ratioDimension t D = dim)
    (ext : NormalizedExtension)
    (code : ∀ Z : Set T, IsClosed Z → Zᶜ.Nonempty →
      (∀ y : Spec (CommRingCat.of L) ⟶ T, y ≫ t = 𝟙 _ → y (IsLocalRing.closedPoint L) ∈ Z) →
      let U := pullback.fst (a.val.family.powers.q n ≫ a.val.family.t) f '' (j '' (p ⁻¹' Zᶜ))
      IsOpen U → U.Nonempty → ∃ u, valid a.val n u = true ∧ (stage a.val n u).V n ⊆ U)
    (view : ∀ u, valid a.val n u = true →
      (checks a (some (packet root (geometricChild stage valid sound) a n u)) n).V = (stage a.val n u).V) :
    ∃ (i : ProjectionPacket (generated root (geometricChild stage valid sound)) Input) (m : ℕ) (x : Smaller (measure (generated root (geometricChild stage valid sound))) a)
        (y : Fin m → Smaller (measure (generated root (geometricChild stage valid sound))) a),
        readPacket (generated root (geometricChild stage valid sound)) a i = .projection m x.val (fun k => (y k).val) ∧
        x.val.val.family = a.val.family.powers.basePart (checks a (some i) m).V ∧
        (∀ k, (y k).val.val.family = a.val.family.powers.fibrePart (checks a (some i) m).V k.val) ∧
        ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W m,
          z ≫ a.val.family.powers.q m ≫ a.val.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ (checks a (some i) m).V m := by
  obtain ⟨Z,closed,proper,cover,op,ne,avoid⟩ :=
    atlas_avoid_projection a n f j p t compat g empty solvers citations hd dimension general ext
  obtain ⟨u,ok,sub⟩ := code Z closed proper cover op ne
  refine geometric_witness stage valid sound root checks a n u ok (view u ok) (avoid _ ?_)
  rw [view u ok]
  exact sub
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
