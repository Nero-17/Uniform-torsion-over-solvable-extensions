import Q473.ModelBridge.BoundedField
import Q473.ModelBridge.Continuity

/-! The endomorphism action for every abelian variety, including CM factors.
The finite array in the statement records the cardinal bound. -/

noncomputable section
namespace Q473.ModelBridge

open Q473.Variety

variable {K : Type} [Field K] [CharZero K]

theorem general_end_action (A : AbelianVariety K)
    {R H : Type} [Ring R] [AddCommGroup H] [Module.Free ℤ H] [Module.Finite ℤ H]
    (act : R →+* AddMonoid.End A.Points) (hinj : Function.Injective act)
    (hgeom : RealizesGeometricEnds act)
    (homology : R →+* Module.End ℤ H) (hf : Function.Injective homology)
    (hdim : Module.finrank ℤ H = 2 * A.dim) :
    ∃ (D : Type) (_ : Group D) (_ : TopologicalSpace D) (_ : T1Space D)
      (ρ : Field.absoluteGaloisGroup K →* D),
      Continuous ρ ∧
      (∃ red : ρ.range → Fin ((2 * A.dim)^2) → Fin ((2 * A.dim)^2) → ZMod 3,
        Function.Injective red) ∧
      ∀ u : R, ∀ σ ∈ ρ.ker, ∀ x : A.Points, act u (σ • x) = σ • act u x := by
  obtain ⟨hfin, hfree⟩ := end_finite_free homology hf
  let ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* (R ≃ₗ[ℤ] R) :=
    endGalois act hinj hgeom.stable
  have hop : IsOpen (ρ.ker : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) := by
    letI : MulAction (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) A.Points :=
      inferInstanceAs (MulAction (Field.absoluteGaloisGroup K) A.Points)
    exact open_kernel_of_geometric_action
      (G := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (M := A.Points)
      (fun x => A.point_stabilizer_isOpen x) act hinj ρ
      (fun σ r x => endGalois_apply act hinj hgeom.stable σ r x)
  have : Finite ρ.range := end_action_finite_range ρ hop
  letI : TopologicalSpace (R ≃ₗ[ℤ] R) := ⊥
  letI : DiscreteTopology (R ≃ₗ[ℤ] R) := ⟨rfl⟩
  refine ⟨R ≃ₗ[ℤ] R, inferInstance, ⊥, inferInstance, endGalois act hinj hgeom.stable,
    continuous_of_open_ker ρ hop, ?_, ?_⟩
  · exact exists_injective_mod_three (X := ρ.range) A.dim
      (end_action_card_le ρ (endRank_le A.dim homology hf hdim))
  · intro u σ hσ
    apply (endGalois_fixed_iff act hinj hgeom.stable σ u).mp
    change endGalois act hinj hgeom.stable σ = 1 at hσ
    rw [hσ]
    rfl

theorem geometric_end_action (A : AbelianVariety K)
    {H : Type} [AddCommGroup H] [Module.Free ℤ H] [Module.Finite ℤ H]
    (homology : ↥(geometricEndRing A) →+* Module.End ℤ H) (hf : Function.Injective homology)
    (hdim : Module.finrank ℤ H = 2 * A.dim) :
    ∃ (D : Type) (_ : Group D) (_ : TopologicalSpace D) (_ : T1Space D)
      (ρ : Field.absoluteGaloisGroup K →* D),
      Continuous ρ ∧
      (∃ red : ρ.range → Fin ((2 * A.dim)^2) → Fin ((2 * A.dim)^2) → ZMod 3,
        Function.Injective red) ∧
      ∀ u : ↥(geometricEndRing A), ∀ σ ∈ ρ.ker, ∀ x : A.Points,
        u.val (σ • x) = σ • u.val x :=
  general_end_action A (geometricEndRing A).subtype
    (fun _ _ h => Subtype.ext h) (geometricEndRing_realizes A) homology hf hdim

end Q473.ModelBridge
