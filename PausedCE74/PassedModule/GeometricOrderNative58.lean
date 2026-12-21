import ClosedLayersNative58
import ClosedFrameFaithfulNative48

noncomputable section
namespace Q473Plus.Lie.Grid.Model
open Q473.Main Q473.Variety Q473.PrimeBridge Q473.DepthBridge

variable {K : Type} [Field K] [NumberField K]
    (B : AbelianVariety (AlgebraicClosure K))

local notation "P" => B.sections (CMBasePoint (AlgebraicClosure K))

def geometricAction58 (S : Subgroup ((AddMonoid.End P)ˣ)) : DistribMulAction S P where
  smul g x := g.val.val x
  one_smul x := rfl
  mul_smul g h x := rfl
  smul_zero g := g.val.val.map_zero
  smul_add g x y := g.val.val.map_add x y

theorem geometric_moves58 (S : Subgroup ((AddMonoid.End P)ˣ)) (g : S) (hg : g ≠ 1) :
    ∃ x : P, g.val.val x ≠ x := by
  by_contra! h
  apply hg
  apply Subtype.ext
  apply Units.ext
  apply AddMonoidHom.ext
  exact h

theorem geometric_torsion62 (comparison : ComplexComparisonAll)
    (S : Subgroup ((AddMonoid.End P)ˣ)) (torsion : ∀ g : S, IsOfFinOrder g)
    (algebraic : ∀ g : S, ∃ f : GroundMap B B,
      ∀ x, f.app (CMBasePoint (AlgebraicClosure K)) x = g.val.val x) :
    Finite S ∧ Nat.card S ≤ 3 ^ ((2*B.dim)*(2*B.dim)) := by
  classical
  letI := geometricAction58 B S
  obtain ⟨layers⟩ := closed_layers58 comparison K
  choose u hu using algebraic
  have faithful : ∀ g : S, (∀ x : P, g • x = x) → g = 1 := by
    intro g h
    by_contra hg
    obtain ⟨x,hx⟩ := geometric_moves58 B S g hg
    exact hx (h x)
  have detect : Function.Injective (fun g : S => fun v => g • layerPoint (layers B) 1 v) := by
    intro g h e
    apply Eq.symm
    apply inv_mul_eq_one.mp
    apply faithful
    refine actual_closed_frame_native48 B layers (h⁻¹ * g) (torsion _)
      (actionDifference48 B (u (h⁻¹ * g))) ?_ ?_
    · intro x
      change (u (h⁻¹ * g)).app (CMBasePoint (AlgebraicClosure K)) x - x = _
      exact congrArg (fun z : P => z - x) (hu (h⁻¹ * g) x)
    · intro v
      have ev : g • layerPoint (layers B) 1 v = h • layerPoint (layers B) 1 v := congrFun e v
      have cancel : (h⁻¹ : S).val.val (h.val.val (layerPoint (layers B) 1 v)) =
          layerPoint (layers B) 1 v :=
        congrArg (fun z : S => z.val.val (layerPoint (layers B) 1 v)) (inv_mul_cancel h)
      exact (congrArg (fun x : P => (h⁻¹ : S).val.val x) ev).trans cancel
  let M : S → (Fin (2*B.dim) → Fin (2*B.dim) → ZMod (3^1)) := fun g =>
    fun i j => PadicInt.toZModPow (p := 3) 1
      ((LayerCoordinates.representation S (layers B) g).val i j)
  have inj : Function.Injective M := by
    intro g h he
    have em : (LayerCoordinates.representation S (layers B) g).val.map
        (PadicInt.toZModPow (p := 3) 1) =
        (LayerCoordinates.representation S (layers B) h).val.map
        (PadicInt.toZModPow (p := 3) 1) := by
      apply Matrix.ext
      intro i j
      exact congrFun (congrFun he i) j
    apply detect
    funext v
    change g • layerPoint (layers B) 1 v = h • layerPoint (layers B) 1 v
    rw [← layerPoint_representation_action S (layers B) 1 (by decide) g v,
      ← layerPoint_representation_action S (layers B) 1 (by decide) h v, em]
  letI : Finite S := Finite.of_injective M inj
  refine ⟨inferInstance, ?_⟩
  letI := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card]
  apply le_trans (Fintype.card_le_of_injective M inj)
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_one, ← pow_mul, le_refl]

theorem geometric_order58 (comparison : ComplexComparisonAll)
    (S : Subgroup ((AddMonoid.End P)ˣ)) [Finite S]
    (algebraic : ∀ g : S, ∃ f : GroundMap B B,
      ∀ x, f.app (CMBasePoint (AlgebraicClosure K)) x = g.val.val x) :
    Nat.card S ≤ 3 ^ ((2*B.dim)*(2*B.dim)) :=
  (geometric_torsion62 B comparison S (fun g => isOfFinOrder_of_finite g) algebraic).2

#print axioms geometric_order58
end Q473Plus.Lie.Grid.Model
