import Q473VolumeParameterLayerSum
import Q473VolumeDiscParameterOrder
namespace Q473Plus.Cad
open Module

theorem volume_disc_layer_endpoint {K k : Type} [Field K] [Field k]
    (ζ : Kˣ) (m e : ℕ) (ord : orderOf ζ = m) (hm : 0 < m)
    (he : e ∣ m) (hp : 0 < e) (A : Subring (PowerSeries K)) [Algebra k A]
    (fixed : ∀ f : PowerSeries K, f ∈ A ↔
      ∀ a n : ℕ, (((ζ ^ e) ^ a : Kˣ) : K) ^ n * PowerSeries.coeff n f =
        PowerSeries.coeff n f) :
    ∃ w x : A, A.subtype w = (PowerSeries.X : PowerSeries K) ^ (m / e) ∧
      A.subtype x = (PowerSeries.X : PowerSeries K) ^ m ∧ x = w ^ e ∧
      (∀ a : ℕ, w ^ a ∣ x ↔ a ≤ e) ∧
      ∀ N : ℕ, e ≤ N →
        (∑ j ∈ Finset.range (min e N), finrank k
          (↥(Ideal.span ({w ^ j} : Set A)) ⧸
            Submodule.comap (Ideal.span ({w ^ j} : Set A)).subtype
              (Ideal.span ({w ^ (j+1)} : Set A)))) =
          e * finrank k (A ⧸ Ideal.span ({w} : Set A)) := by
  obtain ⟨w,x,hw,hx,hpow,ho,_⟩ := volume_disc_parameter_order ζ m e ord hm he hp A fixed
  have hn : w ≠ 0 := by
    intro h
    rw [h, map_zero] at hw
    exact (pow_ne_zero (m / e) PowerSeries.X_ne_zero) hw.symm
  refine ⟨w,x,hw,hx,hpow,ho,?_⟩
  intro N hN
  rw [volume_parameter_layer_sum (k := k) w hn e N, min_eq_left hN]

theorem volume_parameter_residue_layers {R : Type} [CommRing R] [IsDomain R]
    (w : R) (hw : w ≠ 0) (e N : ℕ) (hN : e ≤ N) :
    Nonempty ((∀ j : Fin (min e N), ↥(Ideal.span ({w ^ j.val} : Set R)) ⧸
      Submodule.comap (Ideal.span ({w ^ j.val} : Set R)).subtype
        (Ideal.span ({w ^ (j.val+1)} : Set R))) ≃ₗ[R]
          (Fin e → (R ⧸ Ideal.span ({w} : Set R)))) := by
  rw [min_eq_left hN]
  exact ⟨LinearEquiv.piCongrRight fun j =>
    (Classical.choice (volume_parameter_layer_iso w hw j.val)).symm⟩

end Q473Plus.Cad