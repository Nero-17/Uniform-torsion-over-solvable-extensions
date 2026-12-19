import Q473.HeightBridge.HyperplaneTrivialization

/-! The local quotient before sheafification is the actual equation
quotient of the affine coordinate ring. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
namespace Q473.Height.HyperplaneGerms
noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

section

variable (k : Type) {F : Type} [Field k] [Field F] [Algebra k F]
    {X : TopCat.{0}} (R : X → Subring F) (constants : ∀ p c, algebraMap k F c ∈ R p)
    (G : X → F) (d : ℕ) (U : Opens X) {B : Type} [CommRing B] [Algebra k B]
    [Algebra B F] [IsScalarTower k B F]

theorem local_quotient_equiv (g : F) (hg : g ≠ 0)
    (inj : Function.Injective (algebraMap B F)) (t : B) (ht : algebraMap B F t = 1 / g)
    (reg : ∀ r, r ∈ regular k R constants G d U ↔ r / g ^ d ∈ (algebraMap B F).range)
    (zero : ∀ r, r ∈ killed k R constants G d U ↔
      r / g ^ d * g ∈ (algebraMap B F).range) :
    ∃ e : (B ⧸ Ideal.span ({t} : Set B)) ≃ₗ[k] ↥((twistPresheaf k R constants G d).obj (op U)),
      ∀ (x : B) (r : ↥(regular k R constants G d U)), r.val = algebraMap B F x * g ^ d →
        e (Ideal.Quotient.mk _ x) = twistClass k R constants G d U r := by
  let lift : B →ₗ[k] ↥(regular k R constants G d U) :=
    { toFun := fun x => ⟨algebraMap B F x * g ^ d,
        (reg _).mpr ⟨x, (mul_div_cancel_right₀ _ (pow_ne_zero d hg)).symm⟩⟩
      map_add' := fun x y => Subtype.ext (by simp only [map_add, add_mul, Submodule.coe_add])
      map_smul' := fun c x => Subtype.ext (by
        change algebraMap B F (c • x) * g ^ d = c • (algebraMap B F x * g ^ d)
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply k B F,
          Algebra.smul_def, mul_assoc]) }
  let f := (twistClass k R constants G d U).comp lift
  let π := (Ideal.Quotient.mkₐ k (Ideal.span ({t} : Set B))).toLinearMap
  have surj : Function.Surjective f := by
    intro s
    obtain ⟨r,rfl⟩ := twistClass_surjective k R constants G d U s
    obtain ⟨x,hx⟩ := (reg _).mp r.property
    refine ⟨x, congrArg (twistClass k R constants G d U) (show lift x = r from Subtype.ext ?_)⟩
    change algebraMap B F x * g ^ d = r.val
    rw [hx, div_mul_cancel₀ _ (pow_ne_zero d hg)]
  have kerEq : LinearMap.ker π = LinearMap.ker f := by
    apply Submodule.ext
    intro x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change Ideal.Quotient.mk (Ideal.span ({t} : Set B)) x = 0 ↔
      twistClass k R constants G d U (lift x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      ← map_zero (twistClass k R constants G d U), twistClass_eq, zero]
    change t ∣ x ↔ (algebraMap B F x * g ^ d - 0) / g ^ d * g ∈ (algebraMap B F).range
    rw [sub_zero, mul_div_cancel_right₀ _ (pow_ne_zero d hg)]
    constructor
    · rintro ⟨y,rfl⟩
      refine ⟨y, ?_⟩
      rw [map_mul, ht, mul_right_comm, div_mul_cancel₀ _ hg, one_mul]
    · rintro ⟨y,hy⟩
      refine ⟨y, inj ?_⟩
      rw [map_mul, ht, hy, mul_left_comm, div_mul_cancel₀ _ hg, mul_one]
  let a := π.quotKerEquivOfSurjective (Ideal.Quotient.mkₐ_surjective k _)
  let b := (Submodule.quotEquivOfEq _ _ kerEq).trans (f.quotKerEquivOfSurjective surj)
  refine ⟨a.symm.trans b, fun x r hr => ?_⟩
  change b (a.symm (a (Submodule.Quotient.mk x))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg (twistClass k R constants G d U) (show lift x = r from Subtype.ext hr.symm)

end

variable {k D : Type} [Field k] [Fintype D] [Nonempty D]
    (I : Ideal (MvPolynomial D k)) [GradedRing (quotientPieces I)]
    [IsIntegral (Proj (quotientPieces I))] (i : D) [Nonempty (coordinateOpen I i)]

local notation "Y" => Proj (quotientPieces I)

theorem coordinate_chart_quotient [Algebra k (Y).functionField]
    (constants : ∀ p c, algebraMap k (Y).functionField c ∈ ChartRings.stalkRing Y p)
    (d : ℕ) (U : (Y).Opens) [Nonempty U] (ha : IsAffineOpen U)
    [Algebra k Γ(Y,U)] [IsScalarTower k Γ(Y,U) (Y).functionField]
    (j : D) (hU : U ≤ coordinateOpen I j) :
    ∃ t : Γ(Y,U), algebraMap Γ(Y,U) (Y).functionField t = 1 / genericRatio I i j ∧
      Nonempty ((Γ(Y,U) ⧸ Ideal.span ({t} : Set Γ(Y,U))) ≃ₗ[k]
        ↥((twistPresheaf k (X := (Y).carrier) (ChartRings.stalkRing Y) constants
          (hyperplaneCoordinate I i) d).obj (op U))) := by
  have : Nonempty (coordinateOpen I j) := by
    obtain ⟨p⟩ := ‹Nonempty U›
    exact ⟨⟨p.val, hU p.property⟩⟩
  have hg : genericRatio I i j ≠ 0 := by
    obtain ⟨p⟩ := ‹Nonempty U›
    intro h
    have he := genericRatio_mul I i j (Classical.choose (exists_coordinateOpen I p.val))
    rw [h, zero_mul] at he
    exact hyperplaneCoordinate_ne I i p.val he.symm
  have regularEq : 1 / genericRatio I i j ∈ (algebraMap Γ(Y,U) (Y).functionField).range := by
    rw [ChartRings.mem_range_iff_forall_stalk]
    intro p hp
    have h := (ChartRings.stalkRing Y p).mul_mem (hyperplaneCoordinate_equation I i p)
      (hyperplaneCoordinate_units I i p j (hU hp)).2
    rwa [← mul_div_assoc, div_mul_cancel₀ _ (hyperplaneCoordinate_ne I i p)] at h
  obtain ⟨t, ht⟩ := regularEq
  let := functionField_isFractionRing_of_isAffineOpen Y U ha
  obtain ⟨e, _⟩ := local_quotient_equiv k (X := (Y).carrier) (ChartRings.stalkRing Y)
    constants (hyperplaneCoordinate I i) d U _ hg (IsFractionRing.injective Γ(Y,U) _) t ht
    (regular_iff_coordinate_range I i constants d U j hU)
    (killed_iff_coordinate_range I i constants d U j hU)
  exact ⟨t, ht, ⟨e⟩⟩

end
end Q473.Height.HyperplaneGerms
