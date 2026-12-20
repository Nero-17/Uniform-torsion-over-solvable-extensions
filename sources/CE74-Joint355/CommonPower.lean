import AtlasAffinePower
import CommonRealize
import PositiveInduction
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

set_option maxHeartbeats 2500000 in
theorem powerMap_regular
    {L Ω A R I : Type} [Field L] [NumberField L] [DecidableEq L] [Fintype I]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Algebra L Ω] [Algebra K L] [IsScalarTower K L Ω]
    [CommRing A] [IsDomain A] [Algebra L A] [Algebra.FiniteType L A]
    [CommRing R] [Algebra L R] [IsReduced R] [Algebra.FiniteType L R]
    {c m b : ℕ} (model : Query K (Fin c)) (z : Fin c → L)
    (E : List (Formula K (Fin b ⊕ Fin c))) (w : Formula K (Fin b ⊕ Fin c))
    (F : List (Formula K (Fin m ⊕ Fin c))) (G : Fin b → Formula K (Fin m ⊕ Fin c))
    (h : Atlas.Query.holds id (regularGraph model (basicPatch E w) (vanishes E)
      (vanishes F) (graphEqs G)) (algebraMap L Ω ∘ z))
    (coord : Fin b → A) (full : Algebra.adjoin L (Set.range coord) = ⊤)
    (rel : relations coord (E.map (specializeGraphParameter z)))
    (r : Fin m → R) (span : Algebra.adjoin L (Set.range r) = ⊤)
    (src : relations r (F.map (specializeGraphParameter z)))
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {T : Scheme.{0}} [IsIntegral T]
    (j : Spec (CommRingCat.of R) ⟶ pullback (a.family.powers.q n ≫ a.family.t) f)
    [IsOpenImmersion j]
    (k : Spec (CommRingCat.of A) ⟶ T) [IsOpenImmersion k]
    (t : T ⟶ Spec (CommRingCat.of L))
    (base : k ≫ t = Spec.map (CommRingCat.ofHom (algebraMap L A)))
    (sourceBase : j ≫ pullback.snd _ f = Spec.map (CommRingCat.ofHom (algebraMap L R)))
    (g : T ⟶ projective I) [IsProper t] [Smooth t] [IsClosedImmersion (prod.lift t g)]
    (empty : emptyLogReference t) 
     {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim T = dim)
    (general : ∃ D, fixedCanonical t D ∧ ratioDimension t D = dim)
     :
    AtlasPowerMap a := by
  obtain ⟨_,_,σ,_,dom⟩ := realizeRegular model z E w F G h k coord full rel r span src
  let p := Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k
  have compat : p ≫ t = j ≫ pullback.snd _ f := by
    unfold p
    rw [Category.assoc,base,sourceBase,← Spec.map_comp]
    congr 1
    ext x
    exact σ.commutes x
  exact .model n f j p t compat g empty hd dimension general
#print axioms powerMap_regular
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
