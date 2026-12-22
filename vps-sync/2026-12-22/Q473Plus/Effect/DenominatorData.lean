import Q473Plus.Effect.LiftCut
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {J K S : Type} [Field K] [Field S] [Algebra K S] [Fintype J]
  (A : J → Subalgebra K S) (h : J → Sˣ)
  (j : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (j i)]

theorem denominator_data (V : J → X.Opens) (hv : ∀ i, IsAffineOpen (V i))
    (p : X) (hp : ∀ i, p ∈ V i) (hj : ∀ i, p ∈ tupleOpen A j i)
    (e : X.presheaf.stalk p ≃+* S)
    (realize : ∀ i (a : A i), e (X.presheaf.germ _ p (hj i) (chartLift (j i) a)) = (a : S))
    (r : ∀ _ : J, ∀ q, Γ(X,V q)) (eq : ∀ i q, V q ⊓ V i = X.basicOpen (r i q))
    (rat : ∀ i q, e (X.presheaf.germ _ p (hp q) (r i q)) = (h q : S) / (h i : S))
    (s : ∀ i, Γ(X,V i)) (rangeEq : ∀ i, tupleOpen A j i = X.basicOpen (s i)) :
    ∃ (f : J → Sˣ) (δ : J → ℕ) (b : ∀ _ : J, ∀ q, A q),
      (∀ i q, (b i q : S) = (f i : S) * (h q : S) ^ δ i) ∧
      (∀ i, IsUnit (b i i)) ∧
      ∀ i q, tupleOpen A j q ⊓ tupleOpen A j i = X.basicOpen (chartLift (j q) (b i q)) := by
  have hs (i) : p ∈ X.basicOpen (s i) := (rangeEq i) ▸ (hj i)
  obtain ⟨d,a,cuts,units,values⟩ := refine_cuts V hv p hp r eq s hs
  obtain ⟨b,hb,hu,he⟩ := lift_cut A j _ rangeEq p hs hj e realize a cuts units
  have hz (i) : IsUnit (e (X.presheaf.germ _ p (hp i) (s i))) :=
    ((X.mem_basicOpen (s i) p (hp i)).mp (hs i)).map e
  refine ⟨fun i => (hz i).unit / h i ^ d i,d,b,?_,hu,hb⟩
  intro i q
  rw [he,values,map_mul,map_pow,rat,div_pow]
  simp only [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,IsUnit.unit_spec]
  ring
end
end Q473Plus.Effect.Payload
