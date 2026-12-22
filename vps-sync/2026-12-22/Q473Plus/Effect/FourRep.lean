import Mathlib

namespace Q473Plus.Effect.RankTables

def fourRep (R V : Type*) [Ring R] [AddCommGroup V] [Module ℚ V] [Module R V]
    [SMulCommClass R ℚ V] : Matrix (Fin 4) (Fin 4) R →+* Module.End ℚ (Fin 4 → V) where
  toFun M := {
    toFun x i := ∑ j, M i j • x j
    map_add' := by intros; ext; simp [smul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro a x
      funext i
      simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _ }
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [add_smul, Finset.sum_add_distrib]
  map_one' := by
    ext x i
    simp [Matrix.one_apply,ite_smul]
  map_mul' := by
    intro M N
    apply LinearMap.ext; intro x; funext i
    change (∑ j, (M*N) i j • x j) = ∑ k, M i k • ∑ j, N k j • x j
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
    rw [Finset.sum_comm]

theorem fourRep_apply {R V : Type*} [Ring R] [AddCommGroup V] [Module ℚ V] [Module R V]
    [SMulCommClass R ℚ V] (M : Matrix (Fin 4) (Fin 4) R) (x : Fin 4 → V) (i : Fin 4) :
    fourRep R V M x i = ∑ j, M i j • x j := rfl

end Q473Plus.Effect.RankTables
