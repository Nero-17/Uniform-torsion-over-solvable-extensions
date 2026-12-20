import Q473Plus.BettiTypes

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition

theorem cad_degree_pair {F L E : Type} [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra L E] [Algebra F E] [IsScalarTower F L E]
    [FiniteDimensional F L] [FiniteDimensional L E] {d : ℕ}
    (h : Module.finrank F E ≤ d) :
    Module.finrank F L ≤ d ∧ Module.finrank L E ≤ d := by
  rw [← Module.finrank_mul_finrank F L E] at h
  exact ⟨(Nat.le_mul_of_pos_right _ (show 0 < Module.finrank L E from Module.finrank_pos)).trans h,
    (Nat.le_mul_of_pos_left _ (show 0 < Module.finrank F L from Module.finrank_pos)).trans h⟩

variable {p g d : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

set_option maxHeartbeats 1200000 in
theorem integralTypes_of_closed_degree_towers (analytic : GeometricUniformisation)
    (dual : ∀ i : Member g d, Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    {F : Type} [Field F] [NumberField F] {X : Type}
    (k : X → Type) [∀ x, Field (k x)] [∀ x, NumberField (k x)]
    [∀ x, Algebra F (k x)] [∀ x, FiniteDimensional F (k x)]
    (τ : ∀ x, (AlgebraicClosure (k x) ≃ₐ[k x] AlgebraicClosure (k x)) →* Ambient)
    (cont : ∀ x, Continuous (τ x))
    {B : Type} [Field B] [IsAlgClosed B] [CharZero B]
    (lang : Uniform) (t : Set B) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) B)
    [IsGalois K B] (r : ℕ) (hr : Module.rank (IntermediateField.adjoin ℚ t) K ≤ r)
    (real : ∀ j : Fin (d+1), BettiRealization
      (fun x : {x // Module.finrank F (k x) = j.val} => (τ x.val).range) t K)
    (E : ∀ x, IntermediateField (k x) (AlgebraicClosure (k x)))
    [∀ x, FiniteDimensional (k x) (E x)]
    [∀ x, Algebra F (E x)] [∀ x, IsScalarTower F (k x) (E x)]
    (total : ∀ x, Module.finrank F (E x) ≤ d)
    (fibres : ∀ i, ∃ (x : X) (b : Ambient),
      ((MulAut.conj b).toMonoidHom.comp (zarhinRep analytic i (dual i))).range =
        (E x).fixingSubgroup.map (τ x)) : IntegralTypes g d p := by
  have bounds (x : X) : Module.finrank F (k x) ≤ d ∧ Module.finrank (k x) ↥(E x) ≤ d :=
    cad_degree_pair (F := F) (L := k x) (E := ↥(E x)) (d := d) (total x)
  refine integralTypes_of_betti analytic dual k τ cont lang t ht K r hr
    (fun x => Module.finrank F (k x)) (fun x => (bounds x).1) real ?_
  intro i
  obtain ⟨x,b,hb⟩ := fibres i
  exact ⟨x,E x,inferInstance,(bounds x).2,b,hb⟩

end Q473Plus
