import TrialProduct
import Q473Plus.Effect.ProperCut

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry GeometricFamily
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {K I : Type} [Field K] (π : X ⟶ Spec (CommRingCat.of K))

def equationPatchCut (g : X ⟶ projective I) {n m : ℕ} (e : Fin n ≃ I)
    (C : (Fin m → Fin n) → K) (i : live g) : Set X :=
  let V := projectiveOpen g i
  let s : Γ(X,V) := ∑ w, baseRing π V (C w) * ∏ a, allRatio g (e (w a)) i
  (X.basicOpen s : Set X)ᶜ

def equationClosedCut (g : X ⟶ projective I) {n m : ℕ} (e : Fin n ≃ I)
    (C : (Fin m → Fin n) → K) : Set X :=
  ⋂ i : live g, equationPatchCut π g e C i

set_option maxHeartbeats 1200000 in
theorem equation_patch_cut (g : X ⟶ projective I) {n m : ℕ} (e : Fin n ≃ I)
    (C : (Fin m → Fin n) → K) (i : live g)
    (nz : letI := baseField π
          ∑ u, C u • ∏ a, genericRatios g i (e (u a)) ≠ 0)
    (zero : ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ →
      ∀ v : Fin n → K, hasCoordinates (y ≫ g) (v ∘ e.symm) →
        ∑ w, C w * ∏ a, v (w a) = 0) :
    IsClosed (equationPatchCut π g e C i) ∧ genericPoint X ∉ equationPatchCut π g e C i ∧
      ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ → y (IsLocalRing.closedPoint K) ∈ equationPatchCut π g e C i := by
  let := baseField π
  let V := projectiveOpen g i
  let : Nonempty V := ⟨⟨_,live_point g i⟩⟩
  let s : Γ(X,V) := ∑ w, baseRing π V (C w) * ∏ a, allRatio g (e (w a)) i
  refine ⟨(X.basicOpen s).isOpen.isClosed_compl,?_,?_⟩
  · apply not_not.mpr
    apply (X.mem_basicOpen s _ (live_point g i)).mpr
    change IsUnit (X.germToFunctionField V s : X.functionField)
    apply isUnit_iff_ne_zero.mpr
    simp only [s,map_sum,map_mul,map_prod,base_germ]
    simp only [Algebra.smul_def] at nz
    exact nz
  intro y hy hit
  have h : ⊤ ≤ y ⁻¹ᵁ V := by
    intro x _
    rw [Subsingleton.elim x (IsLocalRing.closedPoint K)]
    exact X.basicOpen_le s hit
  have z := zero y hy (fun j => chartScalar y h (allRatio g (e j) i)) (by
    simpa [Function.comp_def] using all_coordinates g y i h)
  have hz : chartScalar y h s = 0 := by
    unfold chartScalar s
    simp only [map_sum,map_mul,map_prod]
    have hb := chart_base_value π y hy h
    unfold chartScalar at hb
    simp only [hb]
    exact z
  have he : y ⁻¹ᵁ X.basicOpen s = PrimeSpectrum.basicOpen (chartScalar y h s) := by
    unfold chartScalar
    rw [Scheme.preimage_basicOpen,← basicOpen_eq_of_affine']
    unfold Scheme.Hom.appLE
    rw [ConcreteCategory.comp_apply,Scheme.basicOpen_res]
    simp
  rw [hz,PrimeSpectrum.basicOpen_zero] at he
  exact (show IsLocalRing.closedPoint K ∈ (⊥ : (Spec (CommRingCat.of K)).Opens) from
    he.le hit)

set_option maxHeartbeats 1800000 in
theorem equation_family_bound [IsProper π] {B : Scheme.{0}} (s : B ⟶ Spec (CommRingCat.of K))
    (dim : topologicalKrullDim X = 1) (g : X ⟶ projective I) {n m : ℕ} (e : Fin n ≃ I)
    (C : (Fin m → Fin n) → K)
    (nz : letI := baseField π
          ∀ i : live g, ∑ u, C u • ∏ a, genericRatios g i (e (u a)) ≠ 0)
    (zero : ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ →
      ∀ v : Fin n → K, hasCoordinates (y ≫ g) (v ∘ e.symm) →
        ∑ w, C w * ∏ a, v (w a) = 0) :
    IsClosed (equationClosedCut π g e C) ∧
    genericPoint X ∉ equationClosedCut π g e C ∧
    (equationClosedCut π g e C).Finite ∧
    Degree.familyBound (wholeCurveProduct π s) (equationClosedCut π g e C).ncard := by
  letI := baseField π
  have patch := fun i : live g => equation_patch_cut π g e C i (nz i) zero
  have cl : IsClosed (equationClosedCut π g e C) := isClosed_iInter fun i => (patch i).1
  have miss : genericPoint X ∉ equationClosedCut π g e C := by
    intro h
    obtain ⟨i⟩ := has_live g
    exact (patch i).2.1 (Set.mem_iInter.mp h i)
  have ne : (equationClosedCut π g e C)ᶜ.Nonempty := ⟨genericPoint X,miss⟩
  exact ⟨cl,miss,curve_closed_finite π dim _ cl ne,
    whole_curve_product_bound π s dim _ cl ne
      (fun y hy => Set.mem_iInter.mpr fun i => (patch i).2.2 y hy) le_rfl⟩
end
end Q473Plus.Effect.Payload
