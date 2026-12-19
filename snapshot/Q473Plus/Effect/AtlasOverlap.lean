import Q473Plus.Effect.DenominatorData
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {J K S : Type} [Field K] [Field S] [Algebra K S] [Fintype J]
  (A : J → Subalgebra K S) (h : J → Sˣ)
  (j : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (j i)]

theorem atlas_overlap [Nonempty J] (V : J → X.Opens) (hv : ∀ i, IsAffineOpen (V i))
    (p : X) (hp : ∀ i, p ∈ V i) (hj : ∀ i, p ∈ tupleOpen A j i)
    (e : X.presheaf.stalk p ≃+* S)
    (realize : ∀ i (a : A i), e (X.presheaf.germ _ p (hj i) (chartLift (j i) a)) = (a : S))
    (r : ∀ _ : J, ∀ q, Γ(X,V q)) (eq : ∀ i q, V q ⊓ V i = X.basicOpen (r i q))
    (rat : ∀ i q, e (X.presheaf.germ _ p (hp q) (r i q)) = (h q : S) / (h i : S))
    (s : ∀ i, Γ(X,V i)) (rangeEq : ∀ i, tupleOpen A j i = X.basicOpen (s i))
    (D : X.Modules) (g : ∀ i, SheafOfModules.over D (tupleOpen A j i) ≅ SheafOfModules.unit _) :
    ∃ (t f : J → Sˣ) (δ : J → ℕ)
      (ratios : ∀ i q, (f i : S) * (h q : S) ^ δ i ∈ A q),
      (∀ i, IsUnit (⟨_,ratios i i⟩ : A i)) ∧
      (∀ i q, (t i : S) / (t q : S) ∈
        Algebra.adjoin K (insert (((f i : S) * (h q : S) ^ δ i)⁻¹) (A q : Set S))) ∧
      ∀ i k, e.symm (chartFactor h t (0,1) i) • D.presheaf.germ _ p (hj i)
        (frameOfIso D (tupleOpen A j i) (g i)) =
      e.symm (chartFactor h t (0,1) k) • D.presheaf.germ _ p (hj k)
        (frameOfIso D (tupleOpen A j k) (g k)) := by
  obtain ⟨f,d,b,hb,hu,hc⟩ := denominator_data A h j V hv p hp hj e realize r eq rat s rangeEq
  have nz (i q) : (b i q : S) ≠ 0 := by
    rw [hb]
    exact mul_ne_zero (f i).ne_zero (pow_ne_zero _ (h q).ne_zero)
  obtain ⟨t,ht,ho⟩ := geometry_factors A h j p hj e realize D g b nz hc
  have mem (i q) : (f i : S) * (h q : S) ^ d i ∈ A q := by
    rw [← hb]
    exact (b i q).property
  refine ⟨t,f,d,mem,?_,?_,ht⟩
  · intro i
    have q : (⟨_,mem i i⟩ : A i) = b i i := Subtype.ext (hb i i).symm
    rw [q]
    exact hu i
  · intro i q
    rw [← hb]
    exact ho i q
end
end Q473Plus.Effect.Payload
