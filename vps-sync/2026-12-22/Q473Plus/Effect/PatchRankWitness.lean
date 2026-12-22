import Q473Plus.Effect.AtlasRankWitness
import Q473Plus.Effect.SmallerPatch
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
variable {K : Type} [Field K] {Input : Type}
  (root : Ranked K)
  (stage : ∀ a : Ranked K, ∀ n : ℕ, Input → Stage a n)
  (valid : Ranked K → ℕ → Input → Bool)
  (sound : ∀ a n u, valid a n u = true → (stage a n u).Valid)
variable (checks : ∀ a : Subtype (generated root (geometricChild stage valid sound)),
    Option (ProjectionPacket (generated root (geometricChild stage valid sound)) Input) → ∀ n, ProjectionChecks (generated root (geometricChild stage valid sound)) a n)

theorem patch_rank_witness (a : Subtype (generated root (geometricChild stage valid sound))) (n : ℕ)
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
    {R : Type} [CommRing R] [Algebra K R]
    (chart : Spec (CommRingCat.of R) ⟶ a.val.family.powers.W n)
    (dense : DenseRange chart)
    {m : ℕ} (x : Fin m → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (encode : Atlas.Formula K (Fin m) → Input)
    (read : ∀ q, (stage a.val n (encode q)).V n =
      patchOpen chart (MvPolynomial.aeval x (q.poly id)))
    (accept : ∀ q, ((stage a.val n (encode q)).V n).Nonempty → valid a.val n (encode q) = true)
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
  refine atlas_rank_witness root stage valid sound checks a n f j p t compat g empty solvers
    citations hd dimension general ext ?_ view
  intro Z _ _ _ U op ne
  exact encoded_subpatch (fun u => (stage a.val n u).V n) (valid a.val n)
    chart dense x full encode read accept U op ne
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
