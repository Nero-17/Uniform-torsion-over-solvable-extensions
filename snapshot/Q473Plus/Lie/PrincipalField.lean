import Q473.DepthBridge.ActualProducts
import Q473Plus.Lie.PrincipalTwo
import Q473.ModelBridge.EndRelative
import Q473.DepthBridge.GeometricQuotient

namespace Q473Plus
open Matrix
variable (p n : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    (τ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* GL (Fin n) ℤ_[p])

omit [NumberField K] in
theorem principalTwo_preimage (hc : Continuous τ) :
    IsOpen (((principalTwo p n τ.range).comap τ) : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) ∧
    ((principalTwo p n τ.range).comap τ).index ≤ p^(2*n^2) := by
  refine ⟨(principalTwo_open p n τ.range).preimage (show Continuous τ.rangeRestrict from
    hc.subtype_mk (fun x => ⟨x,rfl⟩)), ?_⟩
  rw [Subgroup.index_comap]
  exact principalTwo_index p n τ.range

theorem principalTwo_field (hc : Continuous τ) :
    ∃ F : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K F ∧ Module.finrank K F ≤ p^(2*n^2) ∧
      Module.finrank ℚ F ≤ Module.finrank ℚ K * p^(2*n^2) ∧
      F.fixingSubgroup = (principalTwo p n τ.range).comap τ ∧
      F.fixingSubgroup.map τ = principalTwo p n τ.range := by
  obtain ⟨ho,hi⟩ := principalTwo_preimage p n τ hc
  let V := (principalTwo p n τ.range).comap τ
  let H : ClosedSubgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) := ⟨V,V.isClosed_of_isOpen ho⟩
  let F := IntermediateField.fixedField V
  have hf : F.fixingSubgroup = V := InfiniteGalois.fixingSubgroup_fixedField H
  have hd : FiniteDimensional K F := by
    apply (InfiniteGalois.isOpen_iff_finite F).mp
    rw [hf]
    exact ho
  have hb : Module.finrank K F ≤ p^(2*n^2) := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index,hf]
    exact hi
  refine ⟨F,hd,hb,?_,hf,?_⟩
  · rw [← Module.finrank_mul_finrank ℚ K F]
    exact Nat.mul_le_mul_left _ hb
  · rw [hf]; unfold V; rw [Subgroup.map_comap_eq]
    unfold principalTwo; simp

open Q473.DepthBridge Q473.Variety Q473.ModelBridge Q473.Main
theorem principalTwo_quotients (hc : Continuous τ) (comparison : IntegralComparison)
    (hq : HasFiniteQuotients) (A : AbelianVariety K) :
    ∃ F : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K F ∧ Module.finrank K F ≤ p^(2*n^2) ∧
      Module.finrank ℚ F ≤ Module.finrank ℚ K * p^(2*n^2) ∧
      F.fixingSubgroup.map τ = principalTwo p n τ.range ∧
      ∃ X : BaseChangePoints A F, ∀ (L : AddSubgroup A.Points),
        (L : Set A.Points).Finite →
        (∀ σ : Field.absoluteGaloisGroup K, τ σ ∈ principalTwo p n τ.range →
          ∀ x ∈ L, σ • x ∈ L) →
        ∀ m : ℕ, (∀ x ∈ L, m • x = 0) →
        ∃ (B : AbelianVariety ↥F) (f : GroundMap X.variety B) (u : GroundMap B X.variety),
          B.dim = A.dim ∧ Function.Surjective f.pts ∧
          (∀ x, f.pts x = 0 ↔ X.points x ∈ L) ∧
          ∀ x, u.pts (f.pts x) = m • x := by
  obtain ⟨F,hfin,hrel,habs,hfix,hmap⟩ := principalTwo_field p n τ hc
  let : NumberField F := NumberField.of_module_finite K F
  obtain ⟨X⟩ := baseChange_of_comparison comparison A F hfin
  refine ⟨F,hfin,hrel,habs,hmap,X,?_⟩
  intro L hl hs m hm
  have stable : ∀ z : Field.absoluteGaloisGroup ↥F, ∀ x : X.variety.Points,
      X.points x ∈ L → X.points (z • x) ∈ L := by
    intro z x hx
    obtain ⟨w,hw,he⟩ := X.galois z
    rw [he]
    rw [hfix] at hw
    exact hs w hw _ hx
  obtain ⟨B,f,u,hd,hf,hk,hu⟩ := quotient_factors hq X.variety X.points L hl stable m hm
  exact ⟨B,f,u,hd.trans X.dim,hf,hk,hu⟩

end Q473Plus
