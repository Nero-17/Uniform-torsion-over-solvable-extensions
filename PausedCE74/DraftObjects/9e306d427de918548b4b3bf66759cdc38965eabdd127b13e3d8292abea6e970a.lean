import FamilyLinear
import FamilyCover

open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload
open Q473Plus.Effect.Payload.HilbertParameterCode

namespace Cartier473

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {P X : Scheme.{0}} {m : ℕ}

/-- One global coefficient tuple, restricted to each ambient affine. -/
noncomputable def realLinear (c : K →+* Γ(P, ⊤)) (a : Fin m → K)
    (V : P.affineOpens) (x : Fin m → Γ(P, V.1)) : Γ(P, V.1) :=
  ∑ j, (P.presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op).hom (c (a j)) * x j

theorem realLinear_eval {U : X.OpenCover.{0}} {p : X ⟶ Spec (.of K)}
    (w : HilbertParameterCode U p L m) (y : markedPoints p L)
    (c : K →+* Γ(P, ⊤)) (a : Fin m → K)
    (V : P.affineOpens) (x : Fin m → Γ(P, V.1))
    (ev : Γ(P, V.1) →+* L)
    (hc : ∀ b, ev ((P.presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op).hom
      (c b)) = algebraMap K L b)
    (i : Fin m) (hi : w.homogeneous y i ≠ 0)
    (hx : ∀ j, ev (x j) * w.homogeneous y i = w.homogeneous y j) :
    ev (realLinear c a V x) =
      w.familyLinear (fun j => algebraMap K L (a j)) y i := by
  unfold realLinear HilbertParameterCode.familyLinear
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, hc, (eq_div_iff hi).mpr (hx j)]

theorem realLinear_overlap (c : K →+* Γ(P, ⊤)) (a : Fin m → K)
    (V W B : P.affineOpens) (x : Fin m → Γ(P, V.1)) (z : Fin m → Γ(P, W.1))
    (r : Γ(P, V.1) →+* Γ(P, B.1)) (s : Γ(P, W.1) →+* Γ(P, B.1))
    (hc : ∀ b : K, r ((P.presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op).hom (c b)) =
      s ((P.presheaf.map (homOfLE (show W.1 ≤ ⊤ from le_top)).op).hom (c b)))
    (i k : Fin m) (hi : r (x i) = 1) (h : ∀ j, r (x j) = r (x k) * s (z j)) :
    Ideal.span ({r (realLinear c a V x)} : Set Γ(P, B.1)) =
      Ideal.span ({s (realLinear c a W z)} : Set Γ(P, B.1)) := by
  simp only [realLinear, map_sum, map_mul, hc]
  exact chart_linear_span
    (fun j => s ((P.presheaf.map (homOfLE (show W.1 ≤ ⊤ from le_top)).op).hom (c (a j))))
    (fun j => r (x j)) (fun j => s (z j)) i k hi h

end Cartier473
