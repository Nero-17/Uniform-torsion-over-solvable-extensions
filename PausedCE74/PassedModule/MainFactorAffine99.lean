import MainFactorFrame98
import Q473Plus.Effect.AffineRegular
open AlgebraicGeometry CategoryTheory Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem factorAffine99 {X : Scheme.{0}} (D : X.IdealSheafData) (U : X.affineOpens)
    (n : ℕ) (hn : 0 < n) (a b c u : Γ(X,U.1))
    (eq : (D.ideal U) ^ n = Ideal.span {a}) (hb : b ∈ D.ideal U)
    (hc : c ∈ (D.ideal U) ^ (n-1)) (hu : b * c = a * u)
    (W : X.affineOpens) (hw : W.1 ≤ X.basicOpen u) :
    let r := (X.presheaf.map (homOfLE (hw.trans (X.basicOpen_le u))).op).hom
    Function.Injective (fun z : Γ(X,W.1) => r a * z) →
    ∃ e : Γ(X,W.1) ≃ₗ[Γ(X,W.1)] D.ideal W, ∀ t, (e t : Γ(X,W.1)) = r b * t := by
  intro r reg
  have prod : D.ideal U * (D.ideal U) ^ (n-1) = Ideal.span {a} := by
    rw [← pow_succ', Nat.sub_add_cancel hn, eq]
  have unit : IsUnit (r u) := restrict_unit u hw
  have he : Ideal.map r (D.ideal U) = D.ideal W := D.map_ideal (show W ≤ U from hw.trans (X.basicOpen_le u))
  obtain ⟨e,read,_⟩ := factorFrame98 _ _ a b c u prod hb hc hu r unit reg
  have result : ∃ e : Γ(X,W.1) ≃ₗ[Γ(X,W.1)] Ideal.map r (D.ideal U),
      ∀ t, (e t : Γ(X,W.1)) = r b * t := ⟨e,read⟩
  rw [he] at result
  exact result
#print axioms factorAffine99
end Cartier473
