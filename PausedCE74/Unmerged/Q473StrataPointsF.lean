import Q473StrataPointsB

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K]

theorem atlasOpenSpecLift {X : Scheme.{0}} {A : Type} [CommRing A] [Algebra K A]
    (t : X ⟶ Spec (CommRingCat.of K))
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ t = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (x : Spec (CommRingCat.of K) ⟶ X)
    (hx : x ≫ t = 𝟙 _) (inside : x (IsLocalRing.closedPoint K) ∈ Set.range j) :
    ∃ f : A →ₐ[K] K, Spec.map (CommRingCat.ofHom f.toRingHom) ≫ j = x := by
  have sub : Set.range x ⊆ Set.range j := by
    rintro _ ⟨u,rfl⟩
    rw [Subsingleton.elim u (IsLocalRing.closedPoint K)]
    exact inside
  let g := IsOpenImmersion.lift j x sub
  have fac : g ≫ j = x := IsOpenImmersion.lift_fac j x sub
  have eq : CommRingCat.ofHom (algebraMap K A) ≫ Spec.preimage g =
      𝟙 (CommRingCat.of K) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← hj, ← Category.assoc, fac, hx, Spec.map_id]
  let f : A →ₐ[K] K := ⟨(Spec.preimage g).hom, fun z =>
    congrArg (fun u : CommRingCat.of K ⟶ CommRingCat.of K => u.hom z) eq⟩
  have hf : Spec.map (CommRingCat.ofHom f.toRingHom) = g := Spec.map_preimage g
  exact ⟨f,by rw [hf,fac]⟩

theorem atlasOpenSpecLeafTree (b : Ranked K) {ι σ : Type} (s : Finset ι)
    (U : ι → Set ↥b.family.X) (n : ι → ℕ)
    (cov : ∀ y ∈ b.family.total, ∃ i ∈ s, y ∈ U i)
    (rational : ∀ z, b.family.valid z → z ≫ b.family.t = 𝟙 _)
    (charts : ∀ i ∈ s, ∀ z, b.family.valid z →
      ∃ (A : Type) (_instR : CommRing A) (_instA : Algebra K A)
        (q : MvPolynomial σ K →ₐ[K] A), Function.Surjective q ∧
      ∃ j : Spec (CommRingCat.of A) ⟶ b.family.X, IsOpenImmersion j ∧
      U i ⊆ Set.range j ∧
      j ≫ b.family.π ≫ b.family.t = Spec.map (CommRingCat.ofHom (algebraMap K A)) ∧
      ∃ std : Fin (n i) → σ →₀ ℕ, ∀ p : MvPolynomial σ K,
        ∃ c : Fin (n i) → K, ∀ f : A →ₐ[K] K, Spec.map (CommRingCat.ofHom f.toRingHom) ≫ j ≫ b.family.π = z → f (q p) = f (q
          (∑ j, MvPolynomial.C (c j) * MvPolynomial.monomial (std j) 1))) :
    ∃ m, Tree b m ∧ Degree.familyBound b.family m := by
  refine atlasStandardMonomialLeafTree (σ := σ) b s U n cov ?_
  intro i hi z hz
  obtain ⟨A,rA,aA,q,hq,j,openj,sub,hj,std,red⟩ := charts i hi z hz
  have lift (x : ({b.family with total := b.family.total ∩ U i} :
      GeometricFamily K).points z) : ∃ f : A →ₐ[K] K,
        Spec.map (CommRingCat.ofHom f.toRingHom) ≫ j = x.val := by
    apply atlasOpenSpecLift (b.family.π ≫ b.family.t) j hj x.val _ (sub x.property.2.2)
    have h : x.val ≫ b.family.π = z := x.property.1
    rw [← Category.assoc,h,rational z hz]
  choose f hf using lift
  let coord := fun x t => f x (q (MvPolynomial.X t))
  have ev (x) : MvPolynomial.aeval (coord x) = (f x).comp q := by
    ext t
    simp [coord]
  refine ⟨coord,?_,std,?_⟩
  · intro x y he
    have eq := ev x
    rw [he, ev y] at eq
    have same : f x = f y := by
      apply AlgHom.ext
      intro a
      obtain ⟨p,rfl⟩ := hq a
      exact DFunLike.congr_fun eq.symm p
    apply Subtype.ext
    rw [← hf x, ← hf y, same]
  · intro p
    obtain ⟨c,hc⟩ := red p
    refine ⟨c,?_⟩
    intro x
    have he (r : MvPolynomial σ K) :
        MvPolynomial.eval (coord x) r = f x (q r) := by
      simpa using DFunLike.congr_fun (ev x) r
    have spec : Spec.map (CommRingCat.ofHom (f x).toRingHom) ≫ j ≫ b.family.π = z := by
      rw [← Category.assoc,hf x]
      exact x.property.1
    rw [he p, hc (f x) spec, ← he]
    simp

#print axioms atlasOpenSpecLeafTree
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

