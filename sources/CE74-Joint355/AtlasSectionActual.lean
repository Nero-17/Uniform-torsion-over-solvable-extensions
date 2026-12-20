import CommonNegative
import AtlasSectionMatching
import AtlasSectionNonzero
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
section
variable {k S J Ω : Type} [Field k] [Field S] [Algebra k S] [Field Ω]
    (A : J → Subalgebra k S) (h t : J → Sˣ)
theorem match_local_tuple (d : ℤ × ℤ) (ι : S →+* Ω) (i : J) (a : ∀ j, A j)
    (hm : ∀ j, ι ((a j : S) * chartFactor h t d i) =
      ι ((a i : S) * chartFactor h t d j)) :
    ∃ s : S, (s,a) ∈ tupleSpace A h t d := by
  have hi : chartFactor h t d i ≠ 0 := (h i ^ d.1 * t i ^ d.2 : Sˣ).ne_zero
  refine ⟨(a i : S) / chartFactor h t d i,
    (tupleSpace_iff_mapped_matching A h t ι d _).2 ?_⟩
  intro j
  rw [← map_mul]
  apply congrArg ι
  change (a j : S) = (a i : S) / chartFactor h t d i * chartFactor h t d j
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff hi).2 (ι.injective (hm j))

end
variable {L T Ω : Type} [Field L] [Field T] [Field Ω] [Algebra L Ω]
  {X : Scheme.{0}} [IsIntegral X]
set_option maxHeartbeats 3500000
theorem negative_of_local_evaluation
    (π : X ⟶ Spec (CommRingCat.of L)) (dim : ℕ)
    [IsProper π] {J I : Type} [Fintype I] (U : J → X.Opens) [∀ j, Nonempty (U j)]
    (g : X ⟶ projective I) [IsClosedImmersion (prod.lift π g)]
    (idx : J → live g) (t : J → X.functionFieldˣ) (i : J) {l : ℕ}
    (d : Fin l ≃ live g) (D : X.Modules) (can : fixedCanonical π D)
    (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
    (cover : iSup U = ⊤) (hp : ∀ i, genericPoint X ∈ U i)
    (norm : ∀ i k, chartFactor (fun j => pivots g (idx j)) t (0,1) i • D.presheaf.germ _ _ (hp i)
        (frameOfIso D (U i) (f i)) =
      chartFactor (fun j => pivots g (idx j)) t (0,1) k • D.presheaf.germ _ _ (hp k)
        (frameOfIso D (U k) (f k)))
    (ι : X.functionField →+* T)
    (e : ℕ) (he : 0 < e)
    (w : letI := baseField π
         let A := fun k => imageRing π (U k)
         let h := fun k => pivots g (idx k)
         (∀ q j, (pivots g (d q) : X.functionField)⁻¹ * chartFactor h t (1,0) j ∈ A j) ∧
         ∃ (a : ∀ j, A j) (v : A i →ₐ[L] Ω), v (a i) ≠ 0 ∧
           ∀ j, ι ((a j : X.functionField) * chartFactor h t (-1,e) i) =
             ι ((a i : X.functionField) * chartFactor h t (-1,e) j)) :
    NegativeSectionProof π dim := by
  letI := baseField π
  let A := fun k => imageRing π (U k)
  let h := fun k => pivots g (idx k)
  obtain ⟨reg,a,v,hv,hm⟩ := w
  obtain ⟨s,hs⟩ := match_local_tuple A h t (-1,e) ι i a hm
  let H : Fin l → chartSpace A h t (1,0) := fun q =>
    ⟨(pivots g (d q) : X.functionField)⁻¹,reg q⟩
  refine NegativeSectionProof.tuple U g idx t i d D can f cover hp norm ?_
  exact ⟨fun q => tupleMap A h t (1,0) (H q),fun q => ⟨H q,rfl⟩,
    fun _ => rfl,e,he,(s,a),hs,tuple_local_ne_zero A i v s a hv⟩
#print axioms negative_of_local_evaluation
end Q473Plus.Effect.Payload


