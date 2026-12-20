import Q473Plus.Effect.ComplexAffine
import Q473Plus.Effect.ClosedFactor
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry PrimeSpectrum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem atlasClosedSamples {K : Type} [Field K] (F : GeometricFamily K)
    {Y : Scheme.{0}} (j : Y ⟶ F.X) [IsClosedImmersion j] (n : ℕ)
    (h : ({F with total := F.total ∩ Set.range j} : GeometricFamily K).occurs n) :
    (⟨Y,F.B,j ≫ F.π,F.t,F.base,j ⁻¹' F.total⟩ : GeometricFamily K).occurs n := by
  obtain ⟨b,hb,⟨e⟩⟩ := h
  have lifts (i : Fin n) : ∃ y : Spec (CommRingCat.of K) ⟶ Y, y ≫ j = (e i).val := by
    apply closed_factor
    rintro _ ⟨u,rfl⟩
    rw [Subsingleton.elim u (IsLocalRing.closedPoint K)]
    exact (e i).property.2.2
  choose y hy using lifts
  refine ⟨b,hb,⟨⟨fun i => ⟨y i,?_,?_⟩,?_⟩⟩⟩
  · change y i ≫ j ≫ F.π = b
    rw [← Category.assoc,hy]
    exact (e i).property.1
  · change (y i ≫ j) (IsLocalRing.closedPoint K) ∈ F.total
    rw [hy]
    exact (e i).property.2.1
  · intro i l eq
    have hyl : y i = y l := congrArg Subtype.val eq
    apply e.injective
    apply Subtype.ext
    rw [← hy, ← hy, hyl]

theorem atlasAffinePiece {K R S : Type} [Field K] [CommRing R] [CommRing S]
    [Algebra R S] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K))
    (base : Set (Spec (CommRingCat.of R))) (total : Set (Spec (CommRingCat.of S)))
    (q : Ideal S)
    (good : (affineSource (CommRingCat.ofHom (algebraMap R S)) t base total).FibreAt ℂ) :
    let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk q))
    let G := affineSource (CommRingCat.ofHom (algebraMap R (S ⧸ q))) t base (j ⁻¹' total)
    G.FibreAt ℂ ∧ ∀ n, (affineSource (CommRingCat.ofHom (algebraMap R S)) t base
      (total ∩ zeroLocus (q : Set S))).occurs n → G.occurs n := by
  let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk q))
  have cj : IsClosedImmersion j :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have fac : j ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) =
      Spec.map (CommRingCat.ofHom (algebraMap R (S ⧸ q))) := by
    unfold j
    rw [← Spec.map_comp]
    rfl
  have hj : Set.range j = zeroLocus (q : Set S) := by
    change Set.range (comap (Ideal.Quotient.mk q)) = _
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  dsimp only
  constructor
  · apply good.immersion (G := affineSource (CommRingCat.ofHom (algebraMap R (S ⧸ q))) t base (j ⁻¹' total)) j (inferInstanceAs (IsImmersion j)) (𝟙 (Spec (CommRingCat.of R)))
    exact fac.trans (Category.comp_id (Spec.map (CommRingCat.ofHom (algebraMap R (S ⧸ q))))).symm
  · intro n occ
    rw [← hj] at occ
    have h := atlasClosedSamples (affineSource (CommRingCat.ofHom (algebraMap R S)) t base total) j n occ
    simp only [affineSource,fac] at h ⊢
    exact h

#print axioms atlasAffinePiece
end Q473Plus.Effect.Payload.GeometricFamily


