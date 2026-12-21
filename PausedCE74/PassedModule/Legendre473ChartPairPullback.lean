import Legendre473ChartPairSecantCover

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

abbrev chartPairBase (b : Bool) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ (Chart b)))

abbrev chartPairIso (b c : Bool) :
    pullback (chartPairBase b) (chartPairBase c) ≅
      Spec (CommRingCat.of (Chart b ⊗[ℚ] Chart c)) :=
  pullbackSpecIso ℚ (Chart b) (Chart c)

def chartPairPullbackCover (b c : Bool) :
    (pullback (chartPairBase b) (chartPairBase c)).OpenCover := by
  let U := chartPairSecantCover b c
  let e := chartPairIso b c
  refine { I₀ := U.I₀, X := U.X, f := fun i => U.f i ≫ e.inv, mem₀ := ?_ }
  rw [Scheme.presieve₀_mem_precoverage_iff]
  refine ⟨?_, fun i => inferInstanceAs (IsOpenImmersion (U.f i ≫ e.inv))⟩
  intro z
  obtain ⟨i, w, hw⟩ := U.exists_eq (e.hom z)
  have hw' : U.f i w = e.hom z := by first | exact hw | exact hw.symm
  refine ⟨i, w, ?_⟩
  change e.inv (U.f i w) = z
  rw [hw', ← Scheme.Hom.comp_apply, e.hom_inv_id] <;> rfl

theorem chartPairIso_left (b c : Bool) :
    (chartPairIso b c).inv ≫ pullback.fst (chartPairBase b) (chartPairBase c) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeft : Chart b →ₐ[ℚ] Chart b ⊗[ℚ] Chart c).toRingHom) := by
  simp [chartPairIso, chartPairBase] <;> rfl

theorem chartPairIso_right (b c : Bool) :
    (chartPairIso b c).inv ≫ pullback.snd (chartPairBase b) (chartPairBase c) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : Chart c →ₐ[ℚ] Chart b ⊗[ℚ] Chart c).toRingHom) := by
  simp [chartPairIso, chartPairBase]

end Q473.Legendre473
