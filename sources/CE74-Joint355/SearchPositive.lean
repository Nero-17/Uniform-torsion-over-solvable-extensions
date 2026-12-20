import Positive
import SearchDescent

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload

set_option maxHeartbeats 1800000 in
theorem positive_projection {K α : Type} [Field K] (family : α → GeometricFamily K)
    (a b : α) (fs : List α)
    {L I : Type} [Field L] [NumberField L] [DecidableEq L] [Fintype I]
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {Y T : Scheme.{0}} [IsIntegral T]
    (j : Y ⟶ pullback ((family a).powers.q fs.length ≫ (family a).t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : p ≫ t = j ≫ pullback.snd _ f)
    (g : T ⟶ projective I) [IsProper t] [Smooth t] [IsClosedImmersion (prod.lift t g)]
    (empty : emptyLogReference t) (solvers : primeSolverReference)
    (citations : SchemeCitations) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim T = dim)
    (general : ∃ D, fixedCanonical t D ∧ ratioDimension t D = dim)
    (ext : NormalizedExtension) :
    ExactAnswer t solvers (fun Z =>
      let U := pullback.fst ((family a).powers.q fs.length ≫ (family a).t) f '' (j '' (p ⁻¹' Zᶜ))
      IsOpen U ∧ U.Nonempty ∧
      ∀ V : ∀ i, Set ↥((family a).powers.W i),
      family b = (family a).powers.basePart V →
      (∀ i < fs.length, family (fs[i]?.getD b) = (family a).powers.fibrePart V i) →
      V fs.length ⊆ U →
      ∀ m, (family a).occurs m → sampleCheck (fun x => (family x).occurs) m (.project b fs)) := by
  obtain ⟨R,ring,dom,alg,k,imm,r,base,cl,miss,cover⟩ :=
    validatedPositive t g empty solvers citations hd dimension general ext
  have op := fixed_power_open _ f j p t compat _ cl ⟨genericPoint T,miss⟩ cover
  refine ⟨R,ring,dom,alg,k,imm,r,base,op.1,op.2.1,?_⟩
  intro V hb hf sub
  exact projection_from_cut family a b fs V hb hf f j p t compat _ cl
    ⟨genericPoint T,miss⟩ cover sub

#print axioms positive_projection
end Q473Plus.Effect.FiniteProof
