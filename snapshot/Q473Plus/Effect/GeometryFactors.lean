import Q473Plus.Effect.BasicGerm
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {K S J : Type} [Field K] [Field S] [Algebra K S] [Nonempty J]
  (A : J → Subalgebra K S) (h : J → Sˣ)
  (j : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (j i)]

theorem geometry_factors
    (p : X) (hp : ∀ i, p ∈ tupleOpen A j i) (e : X.presheaf.stalk p ≃+* S)
    (realize : ∀ i (a : A i), e (X.presheaf.germ _ p (hp i) (chartLift (j i) a)) = (a : S))
    (D : X.Modules) (f : ∀ i, SheafOfModules.over D (tupleOpen A j i) ≅ SheafOfModules.unit _)
    (b : ∀ i : J, ∀ q, A q) (nz : ∀ i q, (b i q : S) ≠ 0)
    (cuts : ∀ i q, tupleOpen A j q ⊓ tupleOpen A j i =
      X.basicOpen (chartLift (j q) (b i q))) :
    ∃ t : J → Sˣ,
      (∀ i k, e.symm (chartFactor h t (0,1) i) • D.presheaf.germ _ p (hp i)
        (frameOfIso D (tupleOpen A j i) (f i)) =
      e.symm (chartFactor h t (0,1) k) • D.presheaf.germ _ p (hp k)
        (frameOfIso D (tupleOpen A j k) (f k))) ∧
      ∀ i q, (t i : S) / (t q : S) ∈ Algebra.adjoin K (insert (b i q : S)⁻¹ (A q : Set S)) := by
  obtain ⟨t,ht⟩ := choose_factors D _ f p hp e h
  refine ⟨t,ht,?_⟩
  intro i q
  obtain ⟨a,ha,_⟩ := scaled_transition D _ f p hp e _ ht q i
  have eq : e (X.presheaf.germ (tupleOpen A j q ⊓ tupleOpen A j i) p ⟨hp q,hp i⟩ a) =
      (t i : S) / (t q : S) := by
    apply (eq_div_iff (t q).ne_zero).mpr
    simpa [chartFactor] using ha
  rw [← eq]
  exact basic_germ (A q) (j q) p e (hp q) (realize q) _ (nz i q) _ _ (cuts i q) a
end
end Q473Plus.Effect.Payload
