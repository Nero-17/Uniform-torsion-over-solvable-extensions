import NearbyAlong05
import RankQuot04

namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model

variable {p d r n : ℕ} [Fact p.Prime]
    {R V : Type} [CommRing R] [Algebra ℤ_[p] R] [CommRing V]

theorem nearby_flat_extension (φ : R →+* V) (β : Module.Basis (Fin r) ℤ_[p] R)
    (z : Fin r → Fin d → ℤ_[p]) (k : Fin d) :
    flat (φ.comp (algebraMap ℤ_[p] R)) (fun j => φ (β j)) z k =
      φ (flat (algebraMap ℤ_[p] R) β z k) := by
  simp only [flat, map_sum, map_mul, RingHom.comp_apply]

theorem nearby_scalar_descent (φ : R →+* V) (β : Module.Basis (Fin r) ℤ_[p] R)
    (w : Fin d → R) (i : Fin d) (hi : IsUnit (w i))
    (reflect : ∀ y : R, (p : V)^n ∣ φ y → (p : R)^n ∣ y)
    (z : Fin r → Fin d → ℤ_[p]) :
    along (φ.comp (algebraMap ℤ_[p] R)) (fun j => φ (β j)) ((p : V)^n)
      (fun k => φ (w k)) z ↔ along (algebraMap ℤ_[p] R) β ((p : R)^n) w z := by
  let u := flat (algebraMap ℤ_[p] R) β z
  constructor
  · rintro ⟨c, hc⟩
    have h (k : Fin d) : (p : V)^n ∣ φ (u k) - φ (w k) * c := by
      simpa only [nearby_flat_extension, u] using hc k
    obtain ⟨b, hb⟩ := hi.exists_right_inv
    refine ⟨b * u i, fun k => reflect _ ?_⟩
    change (p : V)^n ∣ φ (u k - w k * (b * u i))
    have h1 : φ (w i) * φ b = 1 := by simpa using congrArg φ hb
    have h2 := dvd_sub (h k) (dvd_mul_of_dvd_right (h i) (φ (w k) * φ b))
    rw [map_sub, map_mul, map_mul]
    have e : φ (u k) - φ (w k) * (φ b * φ (u i)) =
        (φ (u k) - φ (w k) * c) - (φ (w k) * φ b) * (φ (u i) - φ (w i) * c) := by
      linear_combination -(φ (w k) * c) * h1
    rw [e]
    exact h2
  · rintro ⟨c, hc⟩
    refine ⟨φ c, fun k => ?_⟩
    simpa only [nearby_flat_extension, map_sub, map_mul, map_pow, map_natCast] using
      map_dvd φ (hc k)

theorem nearby_rank_inputs (φ : R →+* V) (β : Module.Basis (Fin r) ℤ_[p] R)
    (w : Fin d → R) (i : Fin d) (hi : IsUnit (w i))
    (reflect : ∀ y : R, (p : V)^n ∣ φ y → (p : R)^n ∣ y)
    (N : AddSubgroup (Fin r → Fin d → ZMod (p^n)))
    (mem : ∀ x : Fin r → Fin d → ℤ_[p],
        (fun j k => PadicInt.toZModPow (p := p) n (x j k)) ∈ N ↔
        ∃ a : R, ∀ j k, (p : ℤ_[p])^n ∣ β.equivFun (a * w k) j - x j k)
    {Y : Type} [AddCommGroup Y] [Module ℤ_[p] Y]
    (π : (Fin r → Fin d → ℤ_[p]) →ₗ[ℤ_[p]] Y)
    (quot : ∀ z : Fin r → Fin d → ℤ_[p], (fun j k => PadicInt.toZModPow (p := p) n (z j k)) ∈ N ↔
      ∃ y, π z = (p : ℤ_[p])^n • y) :
    (∀ z, along (φ.comp (algebraMap ℤ_[p] R)) (fun j => φ (β j)) ((p : V)^n)
      (fun k => φ (w k)) z ↔ ∃ y, π z = (p : ℤ_[p])^n • y) ∧
    (∀ k, flat (φ.comp (algebraMap ℤ_[p] R)) (fun j => φ (β j))
      (fun j l => β.equivFun (w l) j) k = φ (w k)) := by
  constructor
  · intro z
    exact (nearby_scalar_descent φ β w i hi reflect z).trans
      ((nearby_marked_quotient β w N mem z).symm.trans (quot z))
  · intro k
    rw [nearby_flat_extension]
    apply congrArg φ
    apply β.equivFun.injective
    rw [nearby_flat_coordinates]
#print axioms nearby_rank_inputs
end Q473Plus.Lie.Nearby

