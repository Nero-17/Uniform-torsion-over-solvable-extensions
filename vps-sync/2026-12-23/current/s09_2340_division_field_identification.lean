import Q473Plus.Lie.PrincipalProduct
import Q473Plus.Effect.DivisionField
import Q473.PrimeBridge.TorusAction
import Q473.PrimeBridge.FromLevels

namespace Q473.CE74.Tower2340
open Q473.Main Q473.Variety Q473.ModelBridge Q473.PrimeBridge Q473.DepthBridge
open Q473Plus.Effect.RankTables

theorem torus_level_two_kernel {g d : ℕ} {H : Member g d → Type}
    [∀ j, AddCommGroup (H j)]
    (ρ : ∀ j : Member g d, MemberOrder j →+* Module.End ℤ (H j))
    (T : ∀ j, TorusAction j (ρ j))
    (i : Member g d) (p : ℕ) [Fact p.Prime]
    (c : H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) (σ : Gal i.K) :
    ((LayerCoordinates.representation (Gal i.K) (torusFamily ρ T i p c) σ).val.map
      (PadicInt.toZModPow 2)) = 1 ↔ σ ∈ (divisionRep i.variety (p^2)).ker := by
  let E := torusFamily ρ T i p c
  have hn : 0 < (2 : ℕ) := by decide
  refine Iff.trans ?_ (divisionRep_ker i.variety (p^2) σ).symm
  constructor
  · intro h x
    let u : killedBy i.variety.Points p 2 := ⟨x.val, x.property⟩
    let y := divisionGalois i.variety (p^2) σ x
    let v : killedBy i.variety.Points p 2 := ⟨y.val, y.property⟩
    have eq := LayerCoordinates.representation_apply (Gal i.K) E 2 hn σ u v rfl
    change (LayerCoordinates.representation (Gal i.K) E σ).val.map
      (PadicInt.toZModPow 2) = 1 at h
    rw [h, Matrix.one_mulVec] at eq
    exact congrArg Subtype.val ((E.coord 2 hn).injective eq.symm)
  · intro h
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [Matrix.one_mulVec]
    obtain ⟨u, hu⟩ := (E.coord 2 hn).surjective (Pi.single j 1)
    rw [← hu]
    exact LayerCoordinates.representation_apply (Gal i.K) E 2 hn σ u u
      (h ⟨u.val, u.property⟩)

end Q473.CE74.Tower2340

namespace Q473.CE74.Tower2340
open Q473.Main Q473.ModelBridge Q473.Limit Q473.PrimeBridge Q473.Variety
open Q473.DepthBridge Q473.Rank Q473.GroupTheory Q473Plus.Lie.Primes

theorem canonical_layer_field {g d : ℕ} {H : Member g d → Type}
    [∀ j, AddCommGroup (H j)]
    (ρ : ∀ j : Member g d, MemberOrder j →+* Module.End ℤ (H j))
    (T : ∀ j, TorusAction j (ρ j))
    (i : Member g d) (p : ℕ) [Fact p.Prime]
    (c : H i ≃ₗ[ℤ] (Fin (2*g) → ℤ)) :
    let τ := LayerCoordinates.representation (Gal i.K) (torusFamily ρ T i p c)
    let V := (Q473Plus.principalTwo p (2*g) τ.range).comap τ
    let F := IntermediateField.fixedField V
    F.fixingSubgroup = V ∧ FiniteDimensional i.K F ∧
      Module.finrank ℚ F ≤ d * p^(2*(2*g)^2) ∧
      ∀ E : IntermediateField i.K (AlgebraicClosure i.K), E.fixingSubgroup = V → E = F := by
  intro τ V F
  have hc : Continuous τ :=
    LayerCoordinates.continuous_representation (Gal i.K) (torusFamily ρ T i p c)
      (hgroup := inferInstanceAs (IsTopologicalGroup
        (AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K)))
      (fun x => i.variety.point_stabilizer_isOpen x)
  have uniq : ∀ E : IntermediateField i.K (AlgebraicClosure i.K),
      E.fixingSubgroup = V → E = F := by
    intro E h
    change E = IntermediateField.fixedField V
    rw [← h, InfiniteGalois.fixedField_fixingSubgroup]
  obtain ⟨E, hfin, _, hdeg, hfix, _⟩ := Q473Plus.principalTwo_field p (2*g) τ hc
  refine ⟨?_, ?_, ?_, uniq⟩
  · rw [← uniq E hfix]
    exact hfix
  · rw [← uniq E hfix]
    exact hfin
  · rw [← uniq E hfix]
    exact hdeg.trans (Nat.mul_le_mul_right _ i.degree)

end Q473.CE74.Tower2340

namespace Q473.CE74.Tower2340
open Q473.Main Q473.Variety Q473.ModelBridge Q473.PrimeBridge Q473.DepthBridge
open Q473Plus.Effect.RankTables

theorem division_field_identification {g d : ℕ} {H : Member g d → Type}
    [∀ j, AddCommGroup (H j)]
    (ρ : ∀ j : Member g d, MemberOrder j →+* Module.End ℤ (H j))
    (T : ∀ j, TorusAction j (ρ j))
    (i : Member g d) (p : ℕ) [Fact p.Prime]
    (c : H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (E : IntermediateField i.K (AlgebraicClosure i.K))
    (hE : E.fixingSubgroup = (divisionRep i.variety (p^2)).ker) :
    let τ := LayerCoordinates.representation (Gal i.K) (torusFamily ρ T i p c)
    E = IntermediateField.fixedField ((Q473Plus.principalTwo p (2*g) τ.range).comap τ) := by
  intro τ
  apply (canonical_layer_field ρ T i p c).2.2.2 E
  rw [hE]
  apply le_antisymm
  · intro σ hσ
    refine ⟨⟨σ, rfl⟩, ?_⟩
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    exact (torus_level_two_kernel ρ T i p c σ).mpr hσ
  · intro σ hσ
    have hker : τ σ ∈ (Matrix.GeneralLinearGroup.map
        (PadicInt.toZModPow (p := p) 2)).ker := hσ.2
    apply (torus_level_two_kernel ρ T i p c σ).mp
    exact congrArg Units.val (MonoidHom.mem_ker.mp hker)

end Q473.CE74.Tower2340
#print axioms Q473.CE74.Tower2340.division_field_identification
