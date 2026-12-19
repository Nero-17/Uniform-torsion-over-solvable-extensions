import Q473Plus.Effect.RealBetti
import Q473.ModelBridge.MemberOpen
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
noncomputable section
variable {K : Type} [Field K] (X : AbelianVariety K)
    {E G : Type} [Ring E] [AddCommGroup G] (identify : E ≃+* ↥(geometricEndRing X))

def conjugateGeometric (a : Field.absoluteGaloisGroup K) :
    ↥(geometricEndRing X) ≃+* ↥(geometricEndRing X) := by
  let f := (geometricEndRing X).subtype
  have inj : Function.Injective f := fun _ _ h => Subtype.ext h
  let c := endGalois f inj (geometricEndRing_realizes X).stable a
  have act : ∀ r x, f (c r) (a • x) = a • f r x :=
    endGalois_apply f inj (geometricEndRing_realizes X).stable a
  refine { c.toAddEquiv with map_mul' := ?_ }
  intro r s
  apply inj
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := (MulAction.surjective a : Function.Surjective (fun y : X.Points => a • y)) x
  change f (c (r*s)) (a • y) = f (c r * c s) (a • y)
  rw [act,map_mul,map_mul]
  change a • f r (f s y) = f (c r) (f (c s) (a • y))
  rw [act,act]

def realConjugation (a : Field.absoluteGaloisGroup K) : E ≃+* E :=
  identify.trans ((conjugateGeometric X a).trans identify.symm)

theorem realConjugation_apply (a : Field.absoluteGaloisGroup K) (y : E) (x : X.Points) :
    (identify (realConjugation X identify a y)).val (a • x) = a • (identify y).val x := by
  unfold realConjugation
  rw [RingEquiv.trans_apply,RingEquiv.trans_apply,RingEquiv.apply_symm_apply]
  exact endGalois_apply (geometricEndRing X).subtype (fun _ _ h => Subtype.ext h)
    (geometricEndRing_realizes X).stable a (identify y) x

variable {N : ℕ} (t : ↥(division X.Points N) ≃+ G × G)
def levelAction : E →+* AddMonoid.End (G × G) :=
  (divisionAction X N t).comp identify.toRingHom

theorem levelAction_apply (y : E) (x : ↥(division X.Points N)) :
    (t.symm (levelAction X identify t y (t x))).val = (identify y).val x.val := by
  let z : ↥(division X.Points N) := ⟨(identify y).val (t.symm (t x)).val,by
    change N • (identify y).val _ = 0
    rw [← map_nsmul,show N • (t.symm (t x)).val = 0 from (t.symm (t x)).property,map_zero]⟩
  change (t.symm (t z)).val = _
  rw [AddEquiv.symm_apply_apply]
  change (identify y).val (t.symm (t x)).val = _
  rw [AddEquiv.symm_apply_apply]

theorem level_compat (σ : Field.absoluteGaloisGroup K → G ≃+ G)
    (eq : ∀ a x, (t.symm (((σ a).prodCongr (σ a)) x)).val = a • (t.symm x).val)
    (a : Field.absoluteGaloisGroup K) (y : E) (x : G × G) :
    levelAction X identify t (realConjugation X identify a y) x =
      ((σ a).prodCongr (σ a)) (levelAction X identify t y (((σ a).prodCongr (σ a)).symm x)) := by
  have act (z : E) (w : G × G) :
      (t.symm (levelAction X identify t z w)).val = (identify z).val (t.symm w).val := by
    simpa only [AddEquiv.apply_symm_apply] using levelAction_apply X identify t z (t.symm w)
  obtain ⟨w,rfl⟩ := ((σ a).prodCongr (σ a)).surjective x
  apply t.symm.injective
  apply Subtype.ext
  rw [AddEquiv.symm_apply_apply,act,eq,eq,act,realConjugation_apply]
end
end Q473Plus.Effect.RankTables
