import AtlasStrat23Shrink

namespace Q473Plus.Effect.FiniteProof.Leaf19
open scoped TensorProduct

theorem fibreTensorOntoExplicit {A B Ω σ T : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra A B] [Algebra A Ω] [CommRing T] [Algebra Ω T]
    (η : MvPolynomial σ Ω →ₐ[Ω] T) (onto : Function.Surjective η)
    (f : B →+* T)
    (compat : ∀ a : A, f (algebraMap A B a) =
      algebraMap Ω T (algebraMap A Ω a))
    (vars : ∀ i : σ, ∃ b : B, f b = η (MvPolynomial.X i)) :
    ∃ q : (Ω ⊗[A] B) →+* T, Function.Surjective q ∧
      ∀ s : B, q ((1 : Ω) ⊗ₜ[A] s) = f s := by
  let _ : Algebra A T := ((algebraMap Ω T).comp (algebraMap A Ω)).toAlgebra
  let _ : IsScalarTower A Ω T := IsScalarTower.of_algebraMap_eq
    (R := A) (S := Ω) (A := T) (fun _ => rfl)
  let left : Ω →ₐ[Ω] T := Algebra.ofId Ω T
  let right : B →ₐ[A] T := { f with commutes' := compat }
  let q := Algebra.TensorProduct.lift left right (fun _ _ => Commute.all _ _)
  have hq (s : B) : q ((1 : Ω) ⊗ₜ[A] s) = f s := by
    unfold q
    rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul] <;> rfl
  refine ⟨q.toRingHom, ?_, hq⟩
  intro y
  obtain ⟨p,rfl⟩ := onto y
  change ∃ t, q t = η p
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c ⊗ₜ[A] (1 : B), ?_⟩
    unfold q
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    exact (η.commutes c).symm
  | add p r hp hr =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hr
    exact ⟨u + v, by rw [map_add,hu,hv,map_add]⟩
  | mul_X p i hp =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨b,hb⟩ := vars i
    exact ⟨u * ((1 : Ω) ⊗ₜ[A] b), by rw [map_mul,hu,hq,hb,map_mul]⟩

variable {A B Ω σ : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra A B] [Algebra A Ω] (I : Ideal (MvPolynomial σ Ω))
    (f : B →+* (MvPolynomial σ Ω ⧸ I))
    (compat : ∀ a : A, f (algebraMap A B a) =
      algebraMap Ω (MvPolynomial σ Ω ⧸ I) (algebraMap A Ω a))
    (vars : ∀ i : σ, ∃ b : B, f b = Ideal.Quotient.mk I (MvPolynomial.X i))

include compat vars in
theorem fibreTensorSurjectionExplicit :
    ∃ q : (Ω ⊗[A] B) →+* (MvPolynomial σ Ω ⧸ I), Function.Surjective q ∧
      ∀ s : B, q ((1 : Ω) ⊗ₜ[A] s) = f s :=
  fibreTensorOntoExplicit (Ideal.Quotient.mkₐ Ω I) Ideal.Quotient.mk_surjective f compat vars

include compat vars in
theorem fibreTensorCut (s : B) (hs : f s = 0) :
    ∃ q : ((Ω ⊗[A] B) ⧸ Ideal.span {((1 : Ω) ⊗ₜ[A] s)}) →+* (MvPolynomial σ Ω ⧸ I),
      Function.Surjective q := by
  obtain ⟨q,onto,hq⟩ := fibreTensorSurjectionExplicit I f compat vars
  let J : Ideal (Ω ⊗[A] B) := Ideal.span {((1 : Ω) ⊗ₜ[A] s)}
  have hJ : J ≤ RingHom.ker q := by
    apply Ideal.span_le.mpr
    intro t ht
    obtain rfl : t = ((1 : Ω) ⊗ₜ[A] s) := ht
    exact (hq s).trans hs
  refine ⟨Ideal.Quotient.lift J q (fun t ht => hJ ht), ?_⟩
  intro y
  obtain ⟨t,ht⟩ := onto y
  exact ⟨Ideal.Quotient.mk J t,ht⟩

#print axioms fibreTensorCut
end Q473Plus.Effect.FiniteProof.Leaf19
