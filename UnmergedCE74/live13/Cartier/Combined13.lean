import Image09
import Ext12
import Frame12

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem fibreChartPower13 {D X P T : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P)
    (b : T ⟶ P) [IsClosedImmersion d] [IsClosedImmersion i]
    (V : T.affineOpens) (s : Γ(T, V.1)) (n : ℕ) :
    let U := cover06 (pullback.snd i b) V
    let q := ((pullback.snd i b).appLE V.1 U.1 le_rfl).hom
    ((pullback.snd d (pullback.fst i b)).ker ^ n).ideal U = Ideal.span {q s} ↔
      ((pullback.snd d (pullback.fst i b) ≫ pullback.snd i b).ker.ideal V) ^ n ⊔
        (pullback.snd i b).ker.ideal V = Ideal.span {s} ⊔ (pullback.snd i b).ker.ideal V := by
  let U := cover06 (pullback.snd i b) V
  let q := ((pullback.snd i b).appLE V.1 U.1 le_rfl).hom
  have ker : RingHom.ker q = (pullback.snd i b).ker.ideal V :=
    closed_appLE_ker (pullback.snd i b) V
  dsimp only
  rw [← ker]
  exact sheaf_power06 (pullback.snd d (pullback.fst i b)).ker U q
    (closed_appLE_surjective (pullback.snd i b) V)
    ((pullback.snd d (pullback.fst i b) ≫ pullback.snd i b).ker.ideal V)
    s n (image09_fibre_chart d i b V U le_rfl)

theorem coverIndependent13 {D X P : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i] (N : ℕ)
    (H : P.IdealSheafData) {ι κ : Type*}
    (V : ι → P.affineOpens) (W : κ → P.affineOpens)
    (cv : ∀ y : P, ∃ j, y ∈ (V j).1)
    (cw : ∀ y : P, ∃ k, y ∈ (W k).1)
    (h : ∀ j, Γ(P, (V j).1)) (g : ∀ k, Γ(P, (W k).1))
    (eh : ∀ j, H.ideal (V j) = Ideal.span {h j})
    (eg : ∀ k, H.ideal (W k) = Ideal.span {g k}) :
    (∀ j, ((d ≫ i).ker.ideal (V j)) ^ (2 * N) ⊔ i.ker.ideal (V j) =
      Ideal.span {h j} ⊔ i.ker.ideal (V j)) ↔
    (∀ k, ((d ≫ i).ker.ideal (W k)) ^ (2 * N) ⊔ i.ker.ideal (W k) =
      Ideal.span {g k} ⊔ i.ker.ideal (W k)) :=
  (ext12 d i N V cv H h eh).symm.trans (ext12 d i N W cw H g eg)

theorem frame13 {R : Type*} [CommRing R] {a b : R} (u v w z : Rˣ) (N : ℕ)
    (reg : Function.Injective (fun t : R => a * t)) (old : b = a * (u : R))
    (newEq : b * (w : R) = (a * (v : R)) * (z : R)) :
    z = v⁻¹ * u * w ∧ z ^ (2*N) = (v⁻¹) ^ (2*N) * u ^ (2*N) * w ^ (2*N) := by
  have eq : u * w = v * z := by
    apply Units.ext
    apply reg
    change a * ((u : R) * (w : R)) = a * ((v : R) * (z : R))
    rw [← mul_assoc, ← mul_assoc, ← old, newEq]
  have hz : z = v⁻¹ * u * w := by
    rw [mul_assoc, eq, inv_mul_cancel_left]
  exact ⟨hz, by rw [hz, mul_pow, mul_pow]⟩

end Cartier473
