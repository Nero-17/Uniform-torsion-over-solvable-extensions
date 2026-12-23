import s05_span_conditional
import s05_stable_conditional
import s05_stable_coord
import s05_stable_iso

namespace Q473.CE74.StableGL4
open Span1349

/-- Shared additive structure, without any bound on multiplication. -/
class Compatible (R : Type*) extends Ring R, NormedAddCommGroup R

theorem integral_column {R : Type*} [Ring R] (E : Subring R)
    (A : Matrix (Fin 4) (Fin 4) R) (hA : ∀ j k, A j k ∈ E)
    (x : Fin 4 → R) (hx : ∀ j, x j ∈ E) (j : Fin 4) :
    A.mulVec x j ∈ E := by
  change (∑ k, A j k * x k) ∈ E
  exact E.sum_mem fun k _ => E.mul_mem (hA j k) (hx k)

variable {R : Type*} [Compatible R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
local notation "F" => (Fin 4 → R)

theorem restrict (E : Subring R) (i : ℕ) (a b p q : ℝ)
    (ha : Minimum (E : Set R) i a) (hb : Minimum (E : Set R) (i+1) b)
    (hab : a < b) (hp : 0 < p) (hq : 0 < q) (gap : p*q*a < b)
    (Tp Tq f : F ≃ₗ[ℝ] F)
    (A B : Matrix (Fin 4) (Fin 4) R)
    (hA : ∀ j k, A j k ∈ E) (hB : ∀ j k, B j k ∈ E)
    (forward : ∀ x, f x = A.mulVec x) (backward : ∀ x, f.symm x = B.mulVec x)
    (unitary : ∀ x, (∑ j, ‖(Tp.symm.trans (f.trans Tq)) x j‖ ^ 2) =
      ∑ j, ‖x j‖ ^ 2)
    (integral : ∀ x : F, (∀ j, x j ∈ E) →
      ∀ j, (p*q) • (Tp.symm.trans (f.trans Tq)) x j ∈ E) :
    let G := Tp.symm.trans (f.trans Tq)
    let D : Set F := {x | ∀ j, x j ∈ E}
    let W := Submodule.pi Set.univ (fun _ : Fin 4 => short (E : Set R) a)
    let U : Set F := ↑W ∩ Tp '' D
    let V : Set F := ↑W ∩ Tq '' D
    ∃ e : U ≃ V, (∀ x : U, (e x).val = G x.val) ∧
      ∀ x y : U, (∑ j, ‖(e x).val j - (e y).val j‖ ^ 2) =
        ∑ j, ‖x.val j - y.val j‖ ^ 2 := by
  let G := Tp.symm.trans (f.trans Tq)
  let D : Set F := {x | ∀ j, x j ∈ E}
  have pres : ∀ x, f x ∈ D ↔ x ∈ D := by
    intro x
    constructor
    · intro hx
      have h : f.symm (f x) ∈ D := by
        rw [backward]
        exact integral_column E B hB (f x) hx
      rwa [f.symm_apply_apply] at h
    · intro hx
      rw [forward]
      exact integral_column E A hA x hx
  have hshort := (span_gap ha hb hab).2
  have bound := Q473.Stable.coordinate_bound G unitary
  have himage := Stable1466.stable (E : Set R) (short (E : Set R) a)
    a b p q hp hq gap rfl hshort G integral E.zero_mem bound D Tp Tq f
    (fun _ => rfl) pres
  exact s05_stable_iso G unitary _ _ himage

end Q473.CE74.StableGL4
