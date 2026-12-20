import AtlasStrat23Support
import AtlasLocalImmersion

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload CategoryTheory AlgebraicGeometry MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K B T : Type} [Field K]

theorem chart_fibre_of_le {E L : List (MvPolynomial (B ⊕ T) K)}
    {g : MvPolynomial (B ⊕ T) K} (sub : chartIdeal E g ≤ chartIdeal L g)
    (good : (chartFamily E g).FibreAt ℂ) : (chartFamily L g).FibreAt ℂ := by
  let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor sub))
  have surj : Function.Surjective (Ideal.Quotient.factor sub) := by
    intro y
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ p,rfl⟩
  have ci : IsClosedImmersion j :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Ideal.Quotient.factor sub)) surj
  refine good.immersion (G := chartFamily L g) j (inferInstanceAs (IsImmersion j))
    (𝟙 (chartFamily E g).B) ?_
  refine Eq.trans ?_ (Category.comp_id (chartFamily L g).π).symm
  let u (A : List (MvPolynomial (B ⊕ T) K)) :=
    ((Ideal.Quotient.mkₐ K (chartIdeal A g)).comp
      (rename (fun b : B => some (Sum.inl b)))).toRingHom
  change Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor sub)) ≫
    Spec.map (CommRingCat.ofHom (u E)) = Spec.map (CommRingCat.ofHom (u L))
  rw [← Spec.map_comp]
  rfl

theorem chart_closed_fibre (E H : List (MvPolynomial (B ⊕ T) K))
    (g : MvPolynomial (B ⊕ T) K) (good : (chartFamily E g).FibreAt ℂ) :
    (chartFamily (E ++ H) g).FibreAt ℂ := by
  refine chart_fibre_of_le ?_ good
  apply Ideal.span_mono
  apply Set.insert_subset_insert
  exact Set.image_mono (fun p hp => List.mem_append.mpr (Or.inl hp))

#print axioms chart_fibre_of_le
#print axioms chart_closed_fibre
end Q473Plus.Effect.FiniteProof.Strat23Support
