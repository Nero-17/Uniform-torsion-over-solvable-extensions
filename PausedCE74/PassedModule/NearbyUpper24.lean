import MarkStable24
namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model Q473.Limit Q473.Rank
variable {p d r n : ℕ} [Fact p.Prime]
variable {R V : Type} [CommRing R] [Algebra ℤ_[p] R] [CommRing V] [IsDomain V]
theorem nearby_marked_upper24 (φ : R →+* V) (hp : (p : V) ≠ 0)
    (total : ∀ a b : R, a ∣ b ∨ b ∣ a)
    (localUnit : ∀ a : R, IsUnit (φ a) → IsUnit a)
    (β : Module.Basis (Fin r) ℤ_[p] R)
    (w : Fin d → R) (i : Fin d) (hi : w i = 1)
    (N : AddSubgroup (Fin r → Fin d → ZMod (p^n)))
    (mem : ∀ y, y ∈ N ↔ ∃ a : R, (fun j k =>
      PadicInt.toZModPow (p := p) n (β.equivFun (a * w k) j)) = y)
    (π t : Module.End ℤ_[p] (Fin r × Fin d → ℤ_[p]))
    (ker : (LinearMap.ker (torsionReduction (p^n) π)).comap
      (multipleLattice ℤ_[p] (Fin r × Fin d → ℤ_[p]) (p^n)).mkQ = LinearMap.range t)
    (mark : ∀ z, z ∈ LinearMap.range t ↔
      Function.curry z ∈ nearbyPreimage11 N)
    {σ : Type} [Fintype σ] (A : σ → Matrix (Fin d) (Fin d) ℤ)
    (c : Fin r → Fin r → σ → ℤ_[p])
    (α : Module.End ℤ_[p] (Fin r × Fin d → ℤ_[p]))
    (right : ∀ y, π (t y) = (p : ℤ_[p])^n • y)
    (comp : ∀ y, integralBlockAction A (RingHom.id ℤ_[p]) c y = t (α y)) :
    (∀ y, along (φ.comp (algebraMap ℤ_[p] R)) (fun j => φ (β j)) ((p : V)^n)
      (fun k => φ (w k)) (Function.curry (integralBlockAction A (RingHom.id ℤ_[p]) c y))) ∧
    (∀ k, flat (φ.comp (algebraMap ℤ_[p] R)) (fun j => φ (β j))
      (fun j l => β.equivFun (w l) j) k = φ (w k)) := by
  obtain ⟨line,coord⟩ := nearby_frame_preimage11 φ hp total localUnit β w i hi N mem π t ker mark
  refine ⟨fun y => (line _).mpr ⟨α y, ?_⟩, coord⟩
  rw [comp]
  exact right (α y)

#print axioms nearby_marked_upper24
end Q473Plus.Lie.Nearby
