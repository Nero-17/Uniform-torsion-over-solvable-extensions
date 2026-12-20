import CommonSourceIso
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
open scoped TensorProduct
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 2000000
variable {L K : Type} [Field L] [Field K] [Algebra K L] [Encodable K] [DecidableEq L]
  {a : Ranked K} {n m d : ℕ}

theorem sourcePrincipalOpen (C : SeedAtlas a n)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (x : Fin m → C.R) (y : Fin d → L)
    (hx : Algebra.adjoin K (Set.range x) = ⊤) (hy : Algebra.adjoin K (Set.range y) = ⊤)
    (E : List (Formula K (Fin m))) (F : List (Formula K (Fin d)))
    (he : relations x E) (hf : relations y F) (f : Formula K (Fin (m+d)))
    (h : C.R ⊗[K] L) (hh : chartExpression (tensorGenerators (K:=K) x y) f = h)
    (D : List (Formula L (Fin (m+1))))
    (hd : D = refineEquations (baseEquations L E) (tensorFormula y f)) :
    ∃ j : Spec (CommRingCat.of (affineEquations D)) ⟶
        pullback (a.family.powers.q n ≫ a.family.t) (Spec.map (CommRingCat.ofHom (algebraMap K L))),
      IsOpenImmersion j ∧
      j ≫ pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
        Spec.map (CommRingCat.ofHom (algebraMap L (affineEquations D))) := by
  subst D
  have hs := dual_principal x y hx hy E F he hf f h hh
  exact sourceSeedOpen C base h _ _ hs.2.2.1 hs.2.2.2.1
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
