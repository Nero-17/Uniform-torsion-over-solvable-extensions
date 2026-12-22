import Q473Plus.Effect.FieldEncodes
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {K R I : Type} [Field K] [CommRing R] [Algebra K R]
  (π : X ⟶ Spec (CommRingCat.of K)) (j : Spec (CommRingCat.of R) ⟶ X)
  [IsOpenImmersion j] {n m : ℕ}

theorem field_contact (hbase : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (g : X ⟶ projective I) (e : Fin m ≃ I) (α : K) (x : Fin n → R) (r : Recipe)
    (realize : ∀ (F : Type) [Field F] [Algebra K F] (v : R →ₐ[K] F),
      let vs := recipeEval (algebraMap K F α) (List.ofFn fun a => v (x a)) r
      vs.Nonempty ∧ ∀ ys ∈ vs, ∃ w : Fin m → F,
        hasCoordinates (chartPoint j v ≫ g) (w ∘ e.symm) ∧ List.ofFn w = ys) :
    ∀ (F : Type) [Field F] (y : Spec (CommRingCat.of F) ⟶ X),
      ∀ h : y (IsLocalRing.closedPoint F) ∈ j ''ᵁ ⊤,
      let vs := recipeEval ((Spec.preimage (y ≫ π)).hom α) (pointTuple j x y h) r
      vs.Nonempty ∧ ∀ ys ∈ vs, ∃ w : Fin m → F,
        hasCoordinates (y ≫ g) (w ∘ e.symm) ∧ List.ofFn w = ys := by
  intro F _ y h
  let f : K →+* F := (Spec.preimage (y ≫ π)).hom
  letI := f.toAlgebra
  have hy : y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K F)) :=
    (Spec.map_preimage (y ≫ π)).symm
  obtain ⟨v,hv⟩ := point_factor π j hbase y hy h
  have t : pointTuple j x y h = List.ofFn fun a => v (x a) := by
    have aux (z : Spec (CommRingCat.of F) ⟶ X) (hz : z (IsLocalRing.closedPoint F) ∈ j ''ᵁ ⊤)
        (eq : chartPoint j v = z) : pointTuple j x z hz = List.ofFn fun a => v (x a) := by
      subst z
      exact point_tuple j x v
    exact aux y h hv
  have a := realize F v
  rw [hv] at a
  dsimp only
  rw [t]
  exact a
end
end Q473Plus.Effect.Payload
