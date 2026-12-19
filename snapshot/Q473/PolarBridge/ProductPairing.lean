import Q473.PolarBridge.TorsionConjugation
import Q473.PolarBridge.WeilPair

/-! The product pairing on the fourth power follows from the adjoint
identity on a single copy of the level group. -/

noncomputable section
namespace Q473.PolarBridge

open ActualTorsion

variable {S T V : Type} [Ring S] [AddCommGroup T] [AddCommGroup V]

def sumPairing (e : T →+ T →+ V) : (T × T) →+ (T × T) →+ V where
  toFun x := AddMonoidHom.mk' (fun y => e x.1 y.1 + e x.2 y.2) (by
    intro y z
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel)
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    change e 0 y.1 + e 0 y.2 = 0
    simp
  map_add' := by
    intro x y
    apply AddMonoidHom.ext
    intro z
    change e (x.1 + y.1) z.1 + e (x.2 + y.2) z.2 =
      (e x.1 z.1 + e x.2 z.2) + (e y.1 z.1 + e y.2 z.2)
    simp only [map_add, AddMonoidHom.add_apply]
    abel

theorem sumPairing_apply (e : T →+ T →+ V) (x y : T × T) :
    sumPairing e x y = e x.1 y.1 + e x.2 y.2 := rfl

variable [Module S T]

theorem levelOperator_eq_torsionOperator (B : FourMatrix S) (x : (T × T) × (T × T)) :
    letI := twoColumnModule S T
    levelOperator B x = torsionOperator B x := by
  let m := twoColumnModule S T
  change levelOperator B x = torsionOperator B x
  simp only [levelOperator, Matrix.Module.smul_apply, Fin.sum_univ_two]
  rfl

variable [StarRing S]

theorem sumPairing_adjoint (e : T →+ T →+ V)
    (h : ∀ (a : S) (x y : T), e (a • x) y = e x (star a • y))
    (B : Matrix (Fin 2) (Fin 2) S) (x y : T × T) :
    sumPairing e (pairMul B x) y = sumPairing e x (pairMul (star B) y) := by
  simp only [sumPairing_apply, pairMul, Matrix.star_apply, map_add,
    AddMonoidHom.add_apply, h]
  abel

def productPairing (e : T →+ T →+ V)
    (h : ∀ (a : S) (x y : T), e (a • x) y = e x (star a • y)) :
    letI := twoColumnModule S T
    WeilForm S (T × T) V := by
  letI := twoColumnModule S T
  refine ⟨sumPairing (sumPairing e), ?_⟩
  intro B x y
  rw [levelOperator_eq_torsionOperator, levelOperator_eq_torsionOperator]
  exact sumPairing_adjoint (S := Matrix (Fin 2) (Fin 2) S) (sumPairing e)
    (fun A u v => sumPairing_adjoint e h A u v) B x y

theorem productPairing_apply (e : T →+ T →+ V)
    (h : ∀ (a : S) (x y : T), e (a • x) y = e x (star a • y))
    (x y : (T × T) × (T × T)) :
    letI := twoColumnModule S T
    (productPairing e h).e x y =
      (e x.1.1 y.1.1 + e x.1.2 y.1.2) + (e x.2.1 y.2.1 + e x.2.2 y.2.2) := rfl

end Q473.PolarBridge
end
