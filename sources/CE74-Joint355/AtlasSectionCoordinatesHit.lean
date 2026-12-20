import AtlasSectionHit
import AtlasSectionGeneric19
import AtlasSectionQuery19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open scoped TensorProduct
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4200

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem jointAtlasSectionCoordinatesHit [Algebra K ℂ] {a : Ranked K} {n b : ℕ}
    {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of ℂ)) (g : X ⟶ projective (Fin b))
    [IsClosedImmersion (prod.lift π g)] [Smooth π] [GeometricallyIrreducible π]
    (pos : 0 < topologicalKrullDim X)
    [IsIntegral a.family.B]
    (hr : 0 < a.r) (hd : 0 < a.d)
    (dim : topologicalKrullDim a.family.B ≤ a.d.pred)
    (fib : ∀ i < n, ∀ b, topologicalKrullDim ↥(a.family.powers.p i ⁻¹' {b}) ≤ a.r.pred)
    [GeometricallyIntegral a.family.t] [LocallyOfFiniteType a.family.t]
    [GeometricallyIntegral a.family.π] [Smooth a.family.π]
    (f : (pullback (a.family.powers.q n ≫ a.family.t)
      (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))).RationalMap X)
    [f.IsDominant] [f.IsOver (pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K ℂ)))) π]
    (refs : SchemeCitations) (ref : SimmonsTowsner (AlgebraicClosure K))

    (complexRef : SimmonsTowsner ℂ)
    (empty : ∀ {L : Type} [Field L] [NumberField L] {Y : Scheme.{0}}
      (t : Y ⟶ Spec (CommRingCat.of L)), emptyLogReference t)
    (certificate : ∀ (E : Fin b → List (Formula ℂ (Fin b))),
      allPatchRelations π g (Equiv.refl _) E → ∀ (c : ℕ) (z : Fin c → ℂ)
      (T : Fin b → List (Formula K (Fin b ⊕ Fin c))),
      (∀ i, (T i).map (specializeGraphParameter z) = E i) →
      ∃ (p q m r : ℕ) (u : Fin p → ℂ) (w : Fin q → ℂ) (k : Fin b)
        (N : Formula K (Fin b ⊕ Fin (c+(p+q))))
        (F : Fin r → List (Formula K (Fin m ⊕ Fin (c+(p+q)))))
        (l s i j : Fin r → Fin m) (extra : Query K (Fin (c+(p+q)))),
        Query.holds id extra (Fin.append z (Fin.append u w)) ∧
        (∃ x : Fin b → ℂ, (∀ P ∈ E k, chartExpression x P = 0) ∧
          chartExpression x (specializeGraphParameter (Fin.append z (Fin.append u w)) N) ≠ 0) ∧
        (∀ a (y : Fin m → ℂ),
          (∀ P ∈ (F a).map (specializeGraphParameter (Fin.append z (Fin.append u w))),
            chartExpression y P = 0) → y (l a) * y (i a) = y (s a) * y (j a)) ∧
        ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
          [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin (c+(p+q)) → L),
          let H := fun a => (T a).map (specializeGraphParameter (y ∘ Fin.castAdd (p+q)))
          Query.holds id extra (fun a => (y a : AlgebraicClosure K)) →
          ∀ [inst : IsIntegral (equationTarget H)] [Smooth (equationBase H)]
            [IsProper (equationBase H)]
            [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))],
            allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H →
            Nonempty (SectionChartData H y k N F l s i j)) :
    HitPowerData a := by
  refine jointAtlasSectionHit π g pos hr hd dim fib f refs ref complexRef empty ?_
  intro E patch c z T eq
  obtain ⟨p,q,m,r,u,w,k,N,F,l,s,i,j,extra,ok,⟨x,hx,hn⟩,hg,charts⟩ := certificate E patch c z T eq
  let v := Fin.append z (Fin.append u w)
  have hv : v ∘ Fin.castAdd (p+q) = z := by funext a; simp [v]
  have same := specializeGraphParameter_relabel_list (Fin.castAdd (p+q)) v (T k)
  rw [hv,eq] at same
  rw [← same] at hx
  obtain ⟨hit,glue⟩ := sectionQueriesOfCoordinates v _ N F l s i j x hx hn hg
  refine ⟨p,q,m,r,u,w,k,N,F,l,s,i,j,extra,ok,hit,glue,?_⟩
  intro L nf fin dec enc y H hy integ sm prop closed rels
  obtain ⟨C⟩ := charts L y hy rels
  exact ⟨C.toClosure19⟩
#print axioms jointAtlasSectionCoordinatesHit
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
