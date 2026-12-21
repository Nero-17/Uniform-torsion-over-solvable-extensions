import Q473StrataRecoverRootNative98
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {R A L E O : Type*} [CommRing R] [CommRing A] [Field L] [Field E]

theorem towerRestrictNative99 (u : R →+* A) (q : Polynomial R)
    (w : A) (hw : q.eval₂ u w = 0) (y : A →+* E) (h : AdjoinRoot q →+* E)
    (hy : y.comp (AdjoinRoot.lift u w hw) = h) :
    y.comp u = h.comp (AdjoinRoot.of q) := by
  apply RingHom.ext
  intro a
  simpa using DFunLike.congr_fun hy (AdjoinRoot.of q a)

theorem towerStepNative99 (u : R →+* A) (b : R →+* E) (W : (A →+* E) → Prop)
    (q : Polynomial R) (hq : q.Monic) (w : A) (hw : q.eval₂ u w = 0) (n : ℕ)
    (recBound : ∀ h : AdjoinRoot q →+* E, (∀ a, h (AdjoinRoot.of q a) = b a) →
      Finite {y : A →+* E // W y ∧ y.comp (AdjoinRoot.lift u w hw) = h} ∧
      Nat.card {y : A →+* E // W y ∧ y.comp (AdjoinRoot.lift u w hw) = h} ≤ n) :
    Finite {y : A →+* E // W y ∧ y.comp u = b} ∧
    Nat.card {y : A →+* E // W y ∧ y.comp u = b} ≤ q.natDegree * n := by
  let S := {y : A →+* E // W y ∧ y.comp u = b}
  exact recoverRootBoundNative98 (RingHom.id E) u b q w hw
    (fun y : S => y.val) Subtype.val_injective (fun y => y.property.2)
    W (fun y => y.property.1) hq n (fun h hh => recBound h hh)

theorem towerBoundNative99 (e : L →+* E) (j : R →+* A) (f : R →+* L)
    (p : Polynomial R) (hp : p.Monic) (z : A) (hz : p.eval₂ j z = 0)
    (x : O → A →+* L) (hi : Function.Injective x) (hx : ∀ a, (x a).comp j = f)
    (W : (A →+* E) → Prop) (hW : ∀ a, W (e.comp (x a)))
    (q : Polynomial (AdjoinRoot p)) (hq : q.Monic)
    (w : A) (hw : q.eval₂ (AdjoinRoot.lift j z hz) w = 0) (n : ℕ)
    (recBound : ∀ g : AdjoinRoot p →+* L, (∀ a, g (AdjoinRoot.of p a) = f a) →
      ∀ h : AdjoinRoot q →+* E, (∀ a, h (AdjoinRoot.of q a) = e (g a)) →
      Finite {y : A →+* E // W y ∧
        y.comp (AdjoinRoot.lift (AdjoinRoot.lift j z hz) w hw) = h} ∧
      Nat.card {y : A →+* E // W y ∧
        y.comp (AdjoinRoot.lift (AdjoinRoot.lift j z hz) w hw) = h} ≤ n) :
    Finite O ∧ Nat.card O ≤ p.natDegree * q.natDegree * n := by
  rw [Nat.mul_assoc]
  exact recoverRootBoundNative98 e j f p z hz x hi hx W hW hp (q.natDegree * n)
    (fun g hg => towerStepNative99 (AdjoinRoot.lift j z hz) (e.comp g)
      W q hq w hw n (recBound g hg))
#print axioms towerBoundNative99
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
