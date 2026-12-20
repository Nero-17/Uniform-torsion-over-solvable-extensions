import AtlasDominantTree
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private theorem atlasSupport {A B : Type*} (f : A → B) (p : Strata A) :
    Machine.support (p.reindex f) = (Machine.support p).map f := by
  induction p with
  | finite => rfl
  | recurse => rfl
  | add p q h k => simp only [Strata.reindex,Machine.support,h,k,List.map_append]
  | cover d p h => exact h
  | power n b g => simp [Strata.reindex,Machine.support,List.map_ofFn,Function.comp_def]

theorem atlasPromisedTree {K : Type} [Field K] (a : Ranked K)
    (good : a.family.FibreAt ℂ)
    (ih : ∀ c : Smaller rank a, c.val.family.FibreAt ℂ → ∃ m, Tree c.val m)
    {S : Type} [CommRing S] [IsNoetherianRing S]
    (e : a.family.X ≅ Spec (CommRingCat.of S))
    [IrreducibleSpace a.family.B] {D : ℕ} (hd : D < a.d)
    (dim : topologicalKrullDim a.family.B ≤ D)
    (step : ∀ q : Ideal S, q ∈ minimalPrimes S →
      let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk q)) ≫ e.inv
      IsDominant (j ≫ a.family.π) →
      ∀ b : Ranked K, b.family = ⟨_,a.family.B,j ≫ a.family.π,a.family.t,
        a.family.base,j ⁻¹' a.family.total⟩ → b.r = a.r → b.d = a.d →
      ∀ h : ComplexPromised b, ComplexPromisedStep ⟨b,h⟩) :
    ∃ m, Tree a m ∧ Degree.familyBound a.family m := by
  apply atlasDominantTree a e hd dim good ih
  intro q hq j dom
  have ci : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk q))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have cj : IsClosedImmersion j := by unfold j; infer_instance
  obtain ⟨b,hb,hr,hd'⟩ := atlasClosedRank a j
  have gb : ComplexPromised b := by
    unfold ComplexPromised
    rw [hb]
    exact good.immersion (G := ⟨_,a.family.B,j ≫ a.family.π,a.family.t,
      a.family.base,j ⁻¹' a.family.total⟩) j (inferInstanceAs (IsImmersion j))
      (𝟙 a.family.B) (Category.comp_id (j ≫ a.family.π)).symm
  obtain ⟨p,hp⟩ := step q hq dom b hb hr hd' gb
  let f : Smaller (measure ComplexPromised) ⟨b,gb⟩ →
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
    rw [atlasSupport,List.mem_map] at hc
    obtain ⟨d,_,rfl⟩ := hc
    exact ih ⟨d.val.val,(f d).property⟩ d.val.property
#print axioms atlasPromisedTree
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

