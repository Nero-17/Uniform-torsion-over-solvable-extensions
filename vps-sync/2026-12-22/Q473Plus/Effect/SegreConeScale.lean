import Q473Plus.Effect.ConeScale
import Q473Plus.Effect.SegreGraph

namespace Q473Plus.Effect.Atlas.Query
variable {Ω : Type} [Field Ω] {r : ℕ}

theorem segre_scale (u : Fin 3 → Fin r → Ω) (t : Fin 3 → Ω) :
    segrePoint (t 0 • u 0) (t 1 • u 1) (t 2 • u 2) =
      (t 0 * t 1 * t 2) • segrePoint (u 0) (u 1) (u 2) := by
  funext i
  simp only [segrePoint, Pi.smul_apply, smul_eq_mul]
  ring

end Q473Plus.Effect.Atlas.Query

namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r p t n : ℕ}

theorem segre_cone_scale (c : R → k) (one : R) (idx : Fin n ≃ TripleIndex r)
    (g : Fin t → Formula (R ⊕ Fin p) (Fin 1 × Fin n)) (x : Fin p → Ω)
    (hom : ∀ i, ∃ d, (((g i).recode Formula.coeff
      (fun j => .var j.2)).poly (familyCoeff c x)).IsHomogeneous d)
    (u : Fin 3 → Fin r → Ω) (a : Fin 3 → Ω) (ha : ∀ i, a i ≠ 0) :
    (holds c (coneQuery one g) (Sum.elim x (fun j =>
      segrePoint (a 0 • u 0) (a 1 • u 1) (a 2 • u 2) (idx j.2))) ↔
    holds c (coneQuery one g) (Sum.elim x (fun j =>
      segrePoint (u 0) (u 1) (u 2) (idx j.2)))) := by
  let v := fun j => segrePoint (u 0) (u 1) (u 2) (idx j)
  let z := a 0 * a 1 * a 2
  have nz : z ≠ 0 := mul_ne_zero (mul_ne_zero (ha 0) (ha 1)) (ha 2)
  simp only [segre_scale]
  constructor
  · intro h
    have hv := cone_scale c one g x hom (z • v) h z⁻¹ (inv_ne_zero nz)
    rw [inv_smul_smul₀ nz] at hv
    exact hv
  · intro h
    exact cone_scale c one g x hom v h z nz
end Q473Plus.Effect.Atlas.Query


