import Q473.PolarBridge.ActualTorsion

/-! Pull back geometric endomorphisms and Galois action along a faithful
identification with the full subgroup annihilated by the chosen level. -/

noncomputable section
namespace Q473.PolarBridge

open Q473.Variety Q473.ModelBridge

variable {K : Type} [Field K]

structure TorsionEmbedding (X : AbelianVariety K) (u : ℕ) (T : Type) [AddCommGroup T] where
  emb : T →+ X.Points
  injective : Function.Injective emb
  killed : ∀ x : T, (3 : ℕ) ^ u • emb x = 0
  surj : ∀ y : X.Points, (3 : ℕ) ^ u • y = 0 → ∃ x : T, emb x = y

namespace TorsionEmbedding

variable {X : AbelianVariety K} {u : ℕ} {T : Type} [AddCommGroup T]
  (D : TorsionEmbedding X u T)

/-- Every additive endomorphism preserves the annihilator subgroup. -/
private theorem lift_exists (a : AddMonoid.End X.Points) (x : T) :
    ∃ y, D.emb y = a (D.emb x) := by
  apply D.surj
  rw [← map_nsmul, D.killed, map_zero]

def liftEnd (a : AddMonoid.End X.Points) (x : T) : T :=
  (D.lift_exists a x).choose

theorem emb_liftEnd (a : AddMonoid.End X.Points) (x : T) :
    D.emb (D.liftEnd a x) = a (D.emb x) := (D.lift_exists a x).choose_spec

@[instance_reducible] def pointModule (S : Subring (AddMonoid.End X.Points)) :
    Module ↥S T where
  smul a x := D.liftEnd a.val x
  one_smul := by
    intro x
    apply D.injective
    change D.emb (D.liftEnd 1 x) = D.emb x
    exact D.emb_liftEnd 1 x
  mul_smul := by
    intro a b x
    apply D.injective
    change D.emb (D.liftEnd (a.val * b.val) x) =
      D.emb (D.liftEnd a.val (D.liftEnd b.val x))
    rw [D.emb_liftEnd, D.emb_liftEnd, D.emb_liftEnd]
    rfl
  smul_zero := by
    intro a
    apply D.injective
    change D.emb (D.liftEnd a.val 0) = D.emb 0
    rw [D.emb_liftEnd, map_zero, map_zero]
  smul_add := by
    intro a x y
    apply D.injective
    change D.emb (D.liftEnd a.val (x + y)) =
      D.emb (D.liftEnd a.val x + D.liftEnd a.val y)
    rw [D.emb_liftEnd, map_add, map_add, map_add, D.emb_liftEnd, D.emb_liftEnd]
  add_smul := by
    intro a b x
    apply D.injective
    change D.emb (D.liftEnd (a.val + b.val) x) =
      D.emb (D.liftEnd a.val x + D.liftEnd b.val x)
    rw [D.emb_liftEnd, map_add, D.emb_liftEnd, D.emb_liftEnd]
    rfl
  zero_smul := by
    intro x
    apply D.injective
    change D.emb (D.liftEnd 0 x) = D.emb 0
    rw [D.emb_liftEnd, map_zero]
    rfl

@[instance_reducible] def geometricModule : Module ↥(geometricEndRing X) T :=
  D.pointModule (geometricEndRing X)

@[instance_reducible] def fixedModule (F : IntermediateField K (AlgebraicClosure K)) :
    Module ↥(fixedEndRing X F) T := D.pointModule (fixedEndRing X F)

theorem geomCompatible (a : ↥(geometricEndRing X)) (x : T) :
    letI := D.geometricModule
    D.emb (a • x) = a.val (D.emb x) := D.emb_liftEnd a.val x

theorem fixedCompatible (F : IntermediateField K (AlgebraicClosure K))
    (a : ↥(fixedEndRing X F)) (x : T) :
    letI := D.fixedModule F
    D.emb (a • x) = a.val (D.emb x) := D.emb_liftEnd a.val x

private def pointAction (X : AbelianVariety K) (σ : Field.absoluteGaloisGroup K) :
    AddMonoid.End X.Points := X.restrict (specAction σ)

/-- The geometric point action is pullback along the automorphism of the
geometric test scheme, so the same lift works without further choices. -/
def galois (σ : Field.absoluteGaloisGroup K) : T ≃+ T where
  toFun := D.liftEnd (pointAction X σ)
  invFun := D.liftEnd (pointAction X σ⁻¹)
  left_inv := by
    intro x
    apply D.injective
    rw [D.emb_liftEnd, D.emb_liftEnd]
    exact inv_smul_smul σ (D.emb x)
  right_inv := by
    intro x
    apply D.injective
    rw [D.emb_liftEnd, D.emb_liftEnd]
    exact smul_inv_smul σ (D.emb x)
  map_add' := by
    intro x y
    apply D.injective
    rw [D.emb_liftEnd, map_add, map_add, map_add, D.emb_liftEnd, D.emb_liftEnd]

theorem emb_galois (σ : Field.absoluteGaloisGroup K) (x : T) :
    D.emb (D.galois σ x) = σ • D.emb x :=
  D.emb_liftEnd (pointAction X σ) x

def actual (F : IntermediateField K (AlgebraicClosure K)) :
    letI := D.fixedModule F
    ActualTorsion X F T := by
  letI := D.fixedModule F
  exact {
    emb := D.emb
    injective := D.injective
    act_compat := D.fixedCompatible F
    gal := fun τ => D.galois (show Field.absoluteGaloisGroup K from τ.val)
    gal_compat := fun τ x => D.emb_galois (show Field.absoluteGaloisGroup K from τ.val) x }

end TorsionEmbedding
end Q473.PolarBridge
