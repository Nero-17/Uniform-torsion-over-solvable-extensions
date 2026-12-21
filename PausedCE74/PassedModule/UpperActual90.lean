import UpperAmbient84
import Ext09

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
variable {S X Y : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))
open scoped Pointwise

set_option backward.isDefEq.respectTransparency false in
theorem upperActual90 (d : Y ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i]
    (aff : ∀ j : Fin m, IsAffineOpen (π₂ ⁻¹ᵁ coordOpen j))
    [DecidableEq (MvPolynomial (Fin m) Γ(S, ⊤))]
    (K J : Ideal (MvPolynomial (Fin m) Γ(S, ⊤))) (L : MvPolynomial (Fin m) Γ(S, ⊤))
    (g : Finset (MvPolynomial (Fin m) Γ(S, ⊤))) (N D : ℕ)
    (gen : Ideal.span (↑g : Set (MvPolynomial (Fin m) Γ(S, ⊤))) = K)
    (deg : ∀ a ∈ g ^ (2 * N), ∃ n ≤ D, a.IsHomogeneous n)
    (test : ∀ a : MvPolynomial (Fin m) Γ(S, ⊤), a.IsHomogeneous D →
      a ∈ K ^ (2 * N) → a ∈ Ideal.span {L} ⊔ J)
    (hk : ∀ j, Ideal.map (ambientEval26 (S := S) j) (Ideal.map (dehom11 Γ(S, ⊤) j) J) =
      RingHom.ker (i.app (π₂ ⁻¹ᵁ coordOpen j)).hom)
    (hK : ∀ j, Ideal.map (ambientEval26 (S := S) j) (Ideal.map (dehom11 Γ(S, ⊤) j) K) =
      (d ≫ i).ker.ideal ⟨_, aff j⟩) :
    ∀ j, ((d ≫ i).ker.ideal ⟨_, aff j⟩) ^ (2 * N) ⊔
        RingHom.ker (i.app (π₂ ⁻¹ᵁ coordOpen j)).hom ≤
      Ideal.span {ambientEval26 (S := S) j (dehom11 Γ(S, ⊤) j L)} ⊔
        RingHom.ker (i.app (π₂ ⁻¹ᵁ coordOpen j)).hom := by
  intro j
  have hu := upperAmbient84 i j (aff j) K J L g N D 1 gen deg test (hk j)
  rw [mul_one, pow_one, hK j, ← Ideal.map_pow] at hu
  refine sup_le ?_ le_sup_right
  have hpre := Ideal.map_le_iff_le_comap.mp hu
  rw [Ideal.comap_map_of_surjective _ (i.app_surjective _ (aff j))] at hpre
  exact hpre

set_option backward.isDefEq.respectTransparency false in
theorem upperGlue90 {T : Scheme.{0}} (d : Y ⟶ X) (i : X ⟶ T)
    [IsClosedImmersion d] [IsClosedImmersion i] (N : ℕ)
    (V : Fin m → T.affineOpens) (cover : ∀ y : T, ∃ j, y ∈ (V j).1)
    (H : T.IdealSheafData) (h : ∀ j, Γ(T, (V j).1))
    (eqs : ∀ j, H.ideal (V j) = Ideal.span {h j})
    (up : ∀ j, ((d ≫ i).ker.ideal (V j)) ^ (2 * N) ⊔ RingHom.ker (i.app (V j).1).hom ≤
      Ideal.span {h j} ⊔ RingHom.ker (i.app (V j).1).hom)
    (down : ∀ j, Ideal.span {h j} ≤ ((d ≫ i).ker.ideal (V j)) ^ (2 * N) ⊔ i.ker.ideal (V j)) :
    d.ker ^ (2 * N) = H.comap i := by
  refine ext09 d i N V cover H h eqs ?_
  intro j
  refine le_antisymm ?_ (sup_le (down j) le_sup_right)
  rw [i.ker_apply (V j)]
  exact up j

end Cartier473

