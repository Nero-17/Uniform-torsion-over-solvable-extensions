import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Coset.Card
import Q473Plus.Lie.Primes
import Q473.Rank.Restriction
namespace Q473Plus.Lie.Primes
open Q473.GroupTheory Q473.Rank Q473.Limit

theorem compose_d7_line {G k : Type} [Group G] [Finite G]
    [Field k] [Finite k] {g : ℕ} [Nonempty (Fin (2*g))]
    {F D : Type} [Field F] [Field D] [Algebra F D]
    [FiniteDimensional F D] [IsGalois F D]
    (q : (D ≃ₐ[F] D) →* G) (hq : Function.Surjective q)
    (A : G →* Matrix (Fin (2*g)) (Fin (2*g)) k)
    (x : Fin (2*g) → k) (hx : x ≠ 0) (h : ℕ)
    (hfix : ∀ u ∈ Subgroup.derivedSeries G h, (A u).mulVec x = x)
    (d : ℕ) :
    ∃ (H : Subgroup G) (χ : H → AlgebraicClosure k),
      let L := IntermediateField.adjoin k (Set.range χ)
      let r := Module.finrank k L
      let K' := IntermediateField.fixedField (H.comap q)
      Module.finrank F K' = H.index ∧
      Module.finrank F K' ≤ (2*g)^2 * ((2*g)^2).factorial ∧
      d * Module.finrank F K' ≤ d * ((2*g)^2 * ((2*g)^2).factorial) ∧
      (∀ [Algebra ℚ F] [Algebra ℚ K'] [IsScalarTower ℚ F K'] [FiniteDimensional ℚ F],
        Module.finrank ℚ F ≤ d → Module.finrank ℚ K' ≤ d * ((2*g)^2 * ((2*g)^2).factorial)) ∧
      (∃ v : Fin (2*g) → AlgebraicClosure k, v ≠ 0 ∧
        ∀ u : H, ((A u).map (algebraMap k (AlgebraicClosure k))).mulVec v = χ u • v) ∧
      H.index ≤ (2*g)^2 * ((2*g)^2).factorial ∧
      d * H.index ≤ d * ((2*g)^2 * ((2*g)^2).factorial) ∧
      FiniteDimensional k L ∧ 0 < r ∧ r ≤ 2*g ∧ r*g ≤ 2*g^2 ∧
      ∃ (ψ : H → L) (β : Module.Basis (Fin r) k L) (w : Fin (2*g) → L)
        (W : Submodule k (Fin r × Fin (2*g) → k)),
        (∀ u, (ψ u : AlgebraicClosure k) = χ u) ∧ w ≠ 0 ∧
        (∀ u : H, ((A u).map (algebraMap k L)).mulVec w = ψ u • w) ∧
        (∀ u ∈ H, Set.MapsTo (diagonalBlocks (I := Fin r) (A u))
          (W : Set (Fin r × Fin (2*g) → k)) (W : Set (Fin r × Fin (2*g) → k))) ∧
        combineBlocks β '' (W : Set (Fin r × Fin (2*g) → k)) =
          Set.range (fun c : L => fun a => c * w a) := by
  classical
  let B : G →* Matrix (Fin (2*g)) (Fin (2*g)) (AlgebraicClosure k) :=
    ((algebraMap k (AlgebraicClosure k)).mapMatrix).toMonoidHom.comp A
  let ρ : G →* Module.End (AlgebraicClosure k) ((Fin (2*g)) → AlgebraicClosure k) :=
    { toFun := fun g => (B g).mulVecLin
      map_one' := by rw [map_one, Matrix.mulVecLin_one] <;> rfl
      map_mul' := fun g h => by rw [map_mul, Matrix.mulVecLin_mul] <;> rfl }
  let π : G →* (((Fin (2*g)) → AlgebraicClosure k) ≃ₗ[AlgebraicClosure k] ((Fin (2*g)) → AlgebraicClosure k)) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv
      (AlgebraicClosure k) ((Fin (2*g)) → AlgebraicClosure k)).toMonoidHom.comp ρ.toHomUnits
  have hx' : (algebraMap k (AlgebraicClosure k)) ∘ x ≠ 0 := by
    intro hz
    apply hx
    funext a
    apply (algebraMap k (AlgebraicClosure k)).injective
    rw [Pi.zero_apply, map_zero]
    exact congrFun hz a
  have hfix' : ∀ g ∈ Subgroup.derivedSeries G h,
      π g ((algebraMap k (AlgebraicClosure k)) ∘ x) = (algebraMap k (AlgebraicClosure k)) ∘ x := by
    intro g hg
    funext a
    exact ((algebraMap k (AlgebraicClosure k)).map_mulVec (A g) x a).symm.trans
      (congrArg (algebraMap k (AlgebraicClosure k)) (congrFun (hfix g hg) a))
  letI : Finite (orbitSpanAction π ((algebraMap k (AlgebraicClosure k)) ∘ x)).range :=
    Finite.of_surjective _ (orbitSpanAction π _).rangeRestrict_surjective
  obtain ⟨H, _, hindex, v, hv, _, heigen⟩ :=
    bounded_eigenline_of_derived_fix π _ hx' h hfix' (2*g) (by rw [Module.finrank_pi, Fintype.card_fin])
  have hweight : ∀ g : H, ∃ a : AlgebraicClosure k,
      ((A g).map (algebraMap k (AlgebraicClosure k))).mulVec v = a • v :=
    fun g => heigen g g.property
  choose χ hχ using hweight
  obtain ⟨hdegree, ψ, hψ, w, hw, hline⟩ :=
    weightField_degree_and_descent (fun u : H => A u) χ v hv hχ
  let L := IntermediateField.adjoin k (Set.range χ)
  letI : FiniteDimensional k L := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  let β := Module.finBasis k L
  rw [solvableLineBound_eq] at hindex
  rw [Fintype.card_fin] at hdegree
  have deg : Module.finrank F (IntermediateField.fixedField (H.comap q)) = H.index := by
    rw [← Subgroup.index_comap_of_surjective H hq]
    change _ = Nat.card ((D ≃ₐ[F] D) ⧸ H.comap q)
    apply Nat.eq_of_mul_eq_mul_right
      (show 0 < Module.finrank (IntermediateField.fixedField (H.comap q)) D from
        Module.finrank_pos)
    rw [Module.finrank_mul_finrank, IntermediateField.finrank_fixedField_eq_card,
      ← IsGalois.card_aut_eq_finrank F D]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup (H.comap q)
  refine ⟨H, χ, deg, deg.le.trans hindex, Nat.mul_le_mul_left d (deg.le.trans hindex),
    ?_, ⟨v, hv, hχ⟩, hindex, Nat.mul_le_mul_left d hindex, inferInstance,
    Module.finrank_pos, hdegree, ?_, ψ, β, w, restrictedLine β w,
    hψ, hw, hline, ?_, image_restrictedLine β w⟩
  · intro _ _ _ _ hF
    rw [← Module.finrank_mul_finrank ℚ F (IntermediateField.fixedField (H.comap q))]
    exact Nat.mul_le_mul hF (deg.le.trans hindex)
  · simpa only [pow_two, Nat.mul_assoc] using Nat.mul_le_mul_right g hdegree
  · intro u hu
    exact eigenline_restriction_stable β (A u) w (ψ ⟨u, hu⟩) (hline ⟨u, hu⟩)

end Q473Plus.Lie.Primes
