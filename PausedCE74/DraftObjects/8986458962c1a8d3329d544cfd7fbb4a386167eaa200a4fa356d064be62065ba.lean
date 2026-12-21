import InputPower
import InputDense
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Cartier473
theorem subscheme_dense_cartier {P Y : Scheme.{0}} (J K H : P.IdealSheafData)
    (f : J.subscheme ⟶ Y) [Smooth f] [AlgebraicGeometry.IsIntegral Y]
    (N : ℕ) (hN : 0 < N)
    [NoetherianSpace J.subscheme] {ι : Type*}
    (U : ι → J.subscheme.Opens) (cover : ∀ x : J.subscheme, ∃ i, x ∈ U i)
    (hd : ∀ i, Dense ((Subtype.val : ↥(U i) → J.subscheme) ⁻¹'
      (((H.comap J.subschemeι).support : Set J.subscheme)ᶜ)))
    (tests : ∀ x : J.subscheme, ∃ U : P.affineOpens, J.subschemeι x ∈ U.1 ∧
      (K.ideal U) ^ (2 * N) ⊔ J.ideal U = H.ideal U ⊔ J.ideal U ∧
      ∃ s : Γ(P, U.1), H.ideal U = Ideal.span {s})
    (p : J.subscheme) (V : J.subscheme.affineOpens) (hp : p ∈ V.1) :
    ∃ a : J.subscheme.presheaf.stalk p,
      Ideal.map (J.subscheme.presheaf.germ V.1 p hp).hom
        ((K.comap J.subschemeι).ideal V) = Ideal.span {a} ∧
      Function.Injective (fun t : J.subscheme.presheaf.stalk p => a * t) := by
  exact subscheme_input_cartier J K H f N hN
    (input_dense_avoids U cover (H.comap J.subschemeι) hd) tests p V hp
end Cartier473

