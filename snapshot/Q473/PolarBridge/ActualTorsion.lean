import Q473.ModelBridge.Actual

/-! Matrix action on two copies of a level subgroup, and its compatibility
with the action of the fixing subgroup on actual geometric points. -/

noncomputable section
namespace Q473.PolarBridge

open Q473.Variety Q473.ModelBridge

variable {K : Type} [Field K]

structure ActualTorsion (X : AbelianVariety K) (F : IntermediateField K (AlgebraicClosure K))
    (T : Type) [AddCommGroup T] [Module ↥(fixedEndRing X F) T] where
  emb : T →+ X.Points
  injective : Function.Injective emb
  act_compat : ∀ (a : ↥(fixedEndRing X F)) (x : T), emb (a • x) = a.val (emb x)
  gal : ↥F.fixingSubgroup → (T ≃+ T)
  gal_compat : ∀ (τ : ↥F.fixingSubgroup) (x : T),
    emb (gal τ x) = (show Field.absoluteGaloisGroup K from τ.val) • emb x

namespace ActualTorsion

section Matrix

variable {S T : Type} [Ring S] [AddCommGroup T] [Module S T]

def pairMul (B : Matrix (Fin 2) (Fin 2) S) (x : T × T) : T × T :=
  (B 0 0 • x.1 + B 0 1 • x.2, B 1 0 • x.1 + B 1 1 • x.2)

@[instance_reducible] def twoColumnModule (S T : Type) [Ring S] [AddCommGroup T] [Module S T] :
    Module (Matrix (Fin 2) (Fin 2) S) (T × T) where
  smul := pairMul
  one_smul := by
    intro x
    change pairMul (1 : Matrix (Fin 2) (Fin 2) S) x = x
    simp [pairMul]
  mul_smul := by
    intro B C x
    change pairMul (B * C) x = pairMul B (pairMul C x)
    apply Prod.ext <;>
      simp only [pairMul, Matrix.mul_apply, Fin.sum_univ_two, add_smul, mul_smul, smul_add] <;>
      abel
  smul_zero := by
    intro B
    change pairMul B (0 : T × T) = 0
    simp [pairMul]
  smul_add := by
    intro B x y
    change pairMul B (x + y) = pairMul B x + pairMul B y
    apply Prod.ext <;>
      simp only [pairMul, Prod.fst_add, Prod.snd_add, smul_add] <;> abel
  add_smul := by
    intro B C x
    change pairMul (B + C) x = pairMul B x + pairMul C x
    apply Prod.ext <;>
      simp only [pairMul, Matrix.add_apply, Prod.fst_add, Prod.snd_add, add_smul] <;> abel
  zero_smul := by
    intro x
    change pairMul (0 : Matrix (Fin 2) (Fin 2) S) x = 0
    simp [pairMul]

end Matrix

variable {X : AbelianVariety K} {F : IntermediateField K (AlgebraicClosure K)}
  {T : Type} [AddCommGroup T] [Module ↥(fixedEndRing X F) T] (D : ActualTorsion X F T)

@[instance_reducible] def pairModule (_D : ActualTorsion X F T) :
    Module (Matrix (Fin 2) (Fin 2) ↥(fixedEndRing X F)) (T × T) :=
  twoColumnModule ↥(fixedEndRing X F) T

def σ (τ : ↥F.fixingSubgroup) : (T × T) ≃+ (T × T) :=
  (D.gal τ).prodCongr (D.gal τ)

theorem σ_apply (τ : ↥F.fixingSubgroup) (x : T × T) :
    D.σ τ x = (D.gal τ x.1, D.gal τ x.2) := rfl

theorem pairModule_apply (B : Matrix (Fin 2) (Fin 2) ↥(fixedEndRing X F)) (x : T × T) :
    letI := D.pairModule
    B • x = (B 0 0 • x.1 + B 0 1 • x.2, B 1 0 • x.1 + B 1 1 • x.2) := rfl

theorem gal_smul (τ : ↥F.fixingSubgroup) (a : ↥(fixedEndRing X F)) (x : T) :
    D.gal τ (a • x) = a • D.gal τ x := by
  apply D.injective
  rw [D.gal_compat, D.act_compat, D.act_compat, D.gal_compat]
  exact (a.property.2 τ.val τ.property (D.emb x)).symm

theorem rational (τ : ↥F.fixingSubgroup) (B : Matrix (Fin 2) (Fin 2) ↥(fixedEndRing X F))
    (x : T × T) :
    letI := D.pairModule
    D.σ τ (B • x) = B • D.σ τ x := by
  change (D.gal τ (B 0 0 • x.1 + B 0 1 • x.2), D.gal τ (B 1 0 • x.1 + B 1 1 • x.2)) =
    (B 0 0 • D.gal τ x.1 + B 0 1 • D.gal τ x.2,
     B 1 0 • D.gal τ x.1 + B 1 1 • D.gal τ x.2)
  simp only [map_add, D.gal_smul]

end ActualTorsion
end Q473.PolarBridge
