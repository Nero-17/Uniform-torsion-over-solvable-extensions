import Q473Plus.TatePairing
import Q473Plus.TateCoordEquiv
import Q473Plus.Surface.BracketAction

namespace Q473Plus.Surface.LevelTrace678
open Q473.PrimeBridge Q473.DepthBridge

variable {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]
    (C : LayerCoordinates p (Fin 4) A)

noncomputable def twist (Y : Fin 4 → ℤ_[p]) : Fin 4 → ℤ_[p] :=
  ![Y 2, Y 3, -Y 0, -Y 1]

noncomputable def point (Y : Fin 4 → ℤ_[p]) (n : ℕ) (hn : 0 < n) :
    killedBy A p n :=
  (C.coord n hn).symm (fun i => PadicInt.toZModPow n (twist Y i))

theorem point_component (Y : Fin 4 → ℤ_[p]) (n : ℕ) (hn : 0 < n) :
    point C Y n hn = component ((tateCoordEquiv C).symm (twist Y)) n := by
  let a := (tateCoordEquiv C).symm (twist Y)
  have ha : tateCoord C a = twist Y :=
    (tateCoordEquiv C).apply_symm_apply _
  apply (C.coord n hn).injective
  unfold point
  rw [AddEquiv.apply_symm_apply]
  funext i
  simpa only [ha] using tateCoord_spec C a n hn i

theorem point_step (Y : Fin 4 → ℤ_[p]) (n : ℕ) (hn : 0 < n) :
    p • (point C Y (n+1) (Nat.succ_pos n)).val = (point C Y n hn).val := by
  rw [point_component, point_component]
  exact ((tateCoordEquiv C).symm (twist Y)).property.2.1 n

theorem level_trace (D t v w e f q : ℤ_[p]) (ht : t ≠ 0)
    (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1) (hq : 2*q = 1)
    (X Y : Fin 4 → ℤ_[p]) (n : ℕ) (hn : 0 < n) :
    let E := symplecticBasis D t v w e f q ht he hf hq
    levelPair C n hn X (point C Y n hn) =
      PadicInt.toZModPow n (normalizedTrace D t v w e f ht he hf (E X) (E Y)) := by
  intro E
  have h : normalizedTrace D t v w e f ht he hf (E X) (E Y) = standardPair X Y := by
    apply mul_left_cancel₀ (pow_ne_zero 4 ht)
    rw [← normalizedTrace_spec]
    exact symplecticBasis_pair D t v w e f q ht he hf hq X Y
  rw [h]
  unfold levelPair point
  simp only [AddEquiv.apply_symm_apply]
  simp [Fin.sum_univ_succ, twist, standardPair]
  <;> ring

end Q473Plus.Surface.LevelTrace678
