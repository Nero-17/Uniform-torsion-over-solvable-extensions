import HilbertCutCount
import HilbertCoordinateLift
import HilbertAffineEquiv
import CommonQuotient

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas Degree GeometricFamily.Ranked.ChildTags

noncomputable def hilbertEquations {K : Type} [Field K] {n : ℕ} (E : List (Formula K (Fin n))) :
    Set (MvPolynomial (Fin n) K) :=
  (fun u : Formula K (Fin n) => u.poly id) '' {u | u ∈ E}

theorem hilbert_affine_cover {K : Type} [Field K] {X : Scheme.{0}}
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) {n : U.I₀ → ℕ}
    (E : ∀ i, List (Formula K (Fin (n i))))
    (g : ∀ i, U.X i ≅ Spec (.of (affineEquations (E i))))
    (base : ∀ i, (g i).hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap K (affineEquations (E i)))) = U.f i ≫ p)
    (L : Type) [Field L] [Algebra K L] :
    ∃ chart : (Σ i, points (hilbertEquations (E i)) L) → markedPoints p L,
      Function.Surjective chart := by
  classical
  have localEquiv (i : U.I₀) :
      Nonempty (markedPoints (U.f i ≫ p) L ≃ points (hilbertEquations (E i)) L) := by
    obtain ⟨x,full,rel⟩ := affineEquations_data (E i)
    have fin : (hilbertEquations (E i)).Finite :=
      (show Set.Finite {u | u ∈ E i} from by simpa using (E i).toFinset.finite_toSet).image _
    have pres : Ideal.span (↑fin.toFinset : Set (MvPolynomial (Fin (n i)) K)) =
        RingHom.ker (MvPolynomial.aeval (R := K) x) := by
      rw [Set.Finite.coe_toFinset]
      exact rel.symm
    obtain ⟨a,_⟩ := hilbert_affine_equiv (L := L) x full fin.toFinset pres
    have b : markedPoints (Spec.map (CommRingCat.ofHom
        (algebraMap K (affineEquations (E i))))) L ≃ points (hilbertEquations (E i)) L := by
      simpa only [points, Set.Finite.mem_toFinset] using a
    exact ⟨(hilbertPointEquiv (g i).hom (base i) L).trans b⟩
  let e := fun i => Classical.choice (localEquiv i)
  refine ⟨fun v => chartImage U p (L := L) ⟨v.1,(e v.1).symm v.2⟩,?_⟩
  intro x
  obtain ⟨⟨i,y⟩,hy⟩ := hilbert_chart_surjective U p L x
  refine ⟨⟨i,e i y⟩,?_⟩
  change chartImage U p (L := L) ⟨i,(e i).symm (e i y)⟩ = x
  rw [Equiv.symm_apply_apply]
  exact hy

end Q473Plus.Effect.Payload

