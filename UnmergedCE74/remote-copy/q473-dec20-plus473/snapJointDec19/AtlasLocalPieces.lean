import AtlasLocalDominantTree
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private theorem atlasLocalSupport {A B : Type*} (f : A → B) (p : Strata A) :
    Machine.support (p.reindex f) = (Machine.support p).map f := by
  induction p with
  | finite => rfl
  | recurse => rfl
  | add p q h k => simp only [Strata.reindex,Machine.support,h,k,List.map_append]
  | cover d p h => exact h
  | power n b g => simp [Strata.reindex,Machine.support,List.map_ofFn,Function.comp_def]

theorem atlasLocalPieces {K : Type} [Field K] (a : Ranked K)
    (ha : AtlasLocal a)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m)
    {S : Type} [CommRing S] [IsNoetherianRing S]
    (e : a.family.X ≅ Spec (CommRingCat.of S))
    [IrreducibleSpace a.family.B] {D : ℕ} (hd : D < a.d)
    (dim : topologicalKrullDim a.family.B ≤ D)
    (step : ∀ q : Ideal S, q ∈ minimalPrimes S →
      let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk q)) ≫ e.inv
      IsDominant (j ≫ a.family.π) →
      ∀ b : Ranked K, b.family = ⟨_,a.family.B,j ≫ a.family.π,a.family.t,
        a.family.base,j ⁻¹' a.family.total⟩ → b.r = a.r → b.d = a.d →
      AtlasLocal b → ∃ m, Tree b m) :
    ∃ m, Tree a m ∧ Degree.familyBound a.family m := by
  apply atlasLocalDominantTree a e hd dim ha ih
  intro q hq j dom
  have ci : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk q))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have cj : IsClosedImmersion j := by unfold j; infer_instance
  obtain ⟨b,hb,hr,hd'⟩ := atlasClosedRank a j
  have gb : AtlasLocal b := ha.immersion j hb hd'
  obtain ⟨m,t⟩ := step q hq dom b hb hr hd' gb
  cases t with
  | node _ p hp v _ run kids =>
    let f : Smaller (measure (fun _ : Ranked K => True)) ⟨b,trivial⟩ →
        Smaller (measure (fun _ : Ranked K => True)) ⟨a,trivial⟩ := fun c =>
      ⟨⟨c.val.val,trivial⟩,by
        have h := c.property
        change Prod.Lex (· < ·) (· < ·) (c.val.val.r,c.val.val.d) (b.r,b.d) at h
        rw [hr,hd'] at h
        exact h⟩
    refine ⟨p.reindex f,?_,?_⟩
    · intro n occ
      have occ' : b.family.occurs n := by
        rw [hb]
        exact atlasClosedSamples a.family j n occ
      exact (hp n occ').reindex f _ (fun _ _ h => h)
    · intro c hc
      rw [atlasLocalSupport,List.mem_map] at hc
      obtain ⟨d,hdm,rfl⟩ := hc
      obtain ⟨y,hy⟩ := Machine.evalPartial_reads v p run d hdm
      exact ⟨y,kids d hdm y hy⟩
#print axioms atlasLocalPieces
end Q473Plus.Effect.Payload.GeometricFamily.Ranked


