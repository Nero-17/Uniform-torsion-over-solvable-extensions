import ClosedLayersNative58
import ClosedFrameFaithfulNative48

noncomputable section
namespace Q473Plus.Lie.Grid.Model
open Q473.Main Q473.Variety Q473.PrimeBridge Q473.DepthBridge

variable {K : Type} [Field K] [NumberField K]
    (B : AbelianVariety (AlgebraicClosure K))

local notation "P" => B.sections (CMBasePoint (AlgebraicClosure K))

def geometricAction58 (S : Subgroup (AddAut P)) : DistribMulAction S P where
  smul g x := g.val x
  one_smul x := rfl
  mul_smul g h x := rfl
  smul_zero g := g.val.map_zero
  smul_add g x y := g.val.map_add x y

theorem geometric_moves58 (S : Subgroup (AddAut P)) (g : S) (hg : g ≠ 1) :
    ∃ x : P, g.val x ≠ x := by
  by_contra! h
  apply hg
  apply Subtype.ext
  apply AddEquiv.ext
  exact h

theorem geometric_order58 (comparison : ComplexComparisonAll)
    (S : Subgroup (AddAut P)) [Finite S]
    (algebraic : ∀ g : S, ∃ f : GroundMap B B,
      ∀ x, f.app (CMBasePoint (AlgebraicClosure K)) x = g.val x) :
    Nat.card S ≤ 3 ^ ((2*B.dim)*(2*B.dim)) := by
  classical
  letI := geometricAction58 B S
  letI := Fintype.ofFinite S
  obtain ⟨layers⟩ := closed_layers58 comparison K
  choose u hu using algebraic
  have faithful : ∀ g : S, (∀ x : P, g • x = x) → g = 1 := by
    intro g h
    by_contra hg
    obtain ⟨x,hx⟩ := geometric_moves58 B S g hg
    exact hx (h x)
  have detect := closed_frame_faithful_native48 B layers u hu faithful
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
  rw [Nat.card_eq_fintype_card]
  apply le_trans (Fintype.card_le_of_injective M inj)
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_one, ← pow_mul, le_refl]

#print axioms geometric_order58
end Q473Plus.Lie.Grid.Model
