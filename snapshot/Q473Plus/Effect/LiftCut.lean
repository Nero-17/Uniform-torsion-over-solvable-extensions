import Q473Plus.Effect.RefineCuts
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {J K S : Type} [Field K] [Field S] [Algebra K S]
  (A : J → Subalgebra K S)
  (j : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (j i)]

theorem lift_cut (V : J → X.Opens) (rangeEq : ∀ i, tupleOpen A j i = V i)
    (p : X) (hp : ∀ i, p ∈ V i) (hj : ∀ i, p ∈ tupleOpen A j i)
    (e : X.presheaf.stalk p ≃+* S)
    (realize : ∀ i (a : A i), e (X.presheaf.germ _ p (hj i) (chartLift (j i) a)) = (a : S))
    (a : ∀ _ : J, ∀ i, Γ(X,V i)) (cuts : ∀ i q, X.basicOpen (a i q) = V q ⊓ V i)
    (units : ∀ i, IsUnit (a i i)) :
    ∃ b : ∀ _ : J, ∀ q, A q,
      (∀ i q, tupleOpen A j q ⊓ tupleOpen A j i = X.basicOpen (chartLift (j q) (b i q))) ∧
      (∀ i, IsUnit (b i i)) ∧
      ∀ i q, (b i q : S) = e (X.presheaf.germ _ p (hp q) (a i q)) := by
  let g := fun i => homOfLE (rangeEq i).le
  choose b hb using fun i q => lift_surj (A q) (j q) (X.presheaf.map (g q).op (a i q))
  refine ⟨b,?_,?_,?_⟩
  · intro i q
    rw [hb,Scheme.basicOpen_res,cuts,rangeEq,rangeEq,← inf_assoc, show j q ''ᵁ ⊤ = V q from rangeEq q,inf_idem]
  · intro i
    have z := (units i).map (X.presheaf.map (g i).op).hom
    let F := (j i).appIso ⊤ ≪≫ Scheme.ΓSpecIso (.of (A i))
    have y := z.map F.hom.hom
    change IsUnit (F.hom (X.presheaf.map (g i).op (a i i))) at y
    rw [← hb] at y
    exact (show F.hom (chartLift (j i) (b i i)) = b i i from
      ConcreteCategory.congr_hom F.inv_hom_id (b i i)) ▸ y
  · intro i q
    rw [← realize q (b i q),hb]
    exact congrArg e (ConcreteCategory.congr_hom (X.presheaf.germ_res (g q) p (hj q)) (a i q))
end
end Q473Plus.Effect.Payload
