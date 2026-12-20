import AtlasLocalRecurse
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry PrimeSpectrum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem atlasLocalDominantTree {K S : Type} [Field K] [CommRing S] [IsNoetherianRing S]
    (a : Ranked K) (e : a.family.X ≅ Spec (CommRingCat.of S))
    [IrreducibleSpace a.family.B] {D : ℕ} (hd : D < a.d)
    (dim : topologicalKrullDim a.family.B ≤ D) (ha : AtlasLocal a)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m)
    (dominant : ∀ q : Ideal S, q ∈ minimalPrimes S →
      let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk q)) ≫ e.inv
      IsDominant (j ≫ a.family.π) →
      ∃ p : Strata (Smaller (measure (fun _ : Ranked K => True)) ⟨a,trivial⟩),
        handles ⟨a,trivial⟩ {a.family with total := a.family.total ∩ Set.range j} p ∧
        ∀ c ∈ Machine.support p, ∃ m, Tree c.val.val m) :
    ∃ m, Tree a m ∧ Degree.familyBound a.family m := by
  apply atlasComponentTree a e
  intro q hq
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk q))
  let j := i ≫ e.inv
  have ci : IsClosedImmersion i :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have cj : IsClosedImmersion j := by unfold j; infer_instance
  have hr : Set.range i = zeroLocus (q : Set S) := by
    change Set.range (comap (Ideal.Quotient.mk q)) = _
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker]
  have range : e.hom ⁻¹' (zeroLocus (q : Set S)) = Set.range j := by
    rw [← hr]
    ext x
    constructor
    · rintro ⟨y,hy⟩
      refine ⟨y,?_⟩
      change e.inv (i y) = x
      rw [hy,← Scheme.Hom.comp_apply,e.hom_inv_id]
      rfl
    · rintro ⟨y,rfl⟩
      refine ⟨y,?_⟩
      change i y = e.hom (e.inv (i y))
      rw [← Scheme.Hom.comp_apply,e.inv_hom_id]
      rfl
  let goalFor := fun Z : Set ↥a.family.X =>
    ∃ p : Strata (Smaller (measure (fun _ : Ranked K => True)) ⟨a,trivial⟩),
      handles ⟨a,trivial⟩ {a.family with total := a.family.total ∩ Z} p ∧
      ∀ c ∈ Machine.support p, ∃ m, Tree c.val.val m
  apply (congrArg goalFor range).mpr
  by_cases dom : IsDominant (j ≫ a.family.π)
  · exact dominant q hq dom
  let Z := closure (Set.range (j ≫ a.family.π))
  have ne : Zᶜ.Nonempty := by
    by_contra hn
    apply dom
    rw [isDominant_iff]
    exact fun x => by
      by_contra hx
      exact hn ⟨x,hx⟩
  have small := complement_dim_lt dim (show IsClosed Z from isClosed_closure).isOpen_compl ne
  rw [compl_compl] at small
  exact atlasLocalRecurse a j Z subset_closure hd small isClosed_closure ha ih

#print axioms atlasLocalDominantTree
end Q473Plus.Effect.Payload.GeometricFamily.Ranked





