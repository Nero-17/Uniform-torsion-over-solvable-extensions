import NearbyPreimage11
import QuotIso06
import Q473Plus.Lie.CurriedLattice
namespace Q473Plus.Lie.Nearby
open Q473.Limit Q473.Rank Matrix Grid.Model
variable {p d r n : ℕ} [Fact p.Prime]

theorem nearby_preimage_image12 {R : Type} [CommRing R] [Algebra ℤ_[p] R]
    (β : Module.Basis (Fin r) ℤ_[p] R) (w : Fin d → R)
    (N : AddSubgroup (Fin r → Fin d → ZMod (p^n)))
    (mem : ∀ y, y ∈ N ↔ ∃ a : R, (fun j k =>
      PadicInt.toZModPow (p := p) n (β.equivFun (a * w k) j)) = y) :
    (fun z : Fin r → Fin d → ℤ_[p] => fun j k =>
      PadicInt.toZModPow (p := p) n (z j k)) '' (nearbyPreimage11 N : Set _) =
      (N : Set _) := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact hz
  · intro hy
    obtain ⟨a,ha⟩ := (mem y).mp hy
    refine ⟨fun j k => β.equivFun (a * w k) j, ?_, ha⟩
    exact (mem _).mpr ⟨a,rfl⟩

theorem nearby_iso_mark12 {σ : Type} [Fintype σ] {C : ℕ}
    (A : σ → Matrix (Fin d) (Fin d) ℤ)
    (N : AddSubgroup (Fin r → Fin d → ZMod (p^n)))
    (iso : HasIsogenyData A (curriedLattice p (nearbyPreimage11 N)) n C) :
    ∃ (π t α : Module.End ℤ_[p] (Fin r × Fin d → ℤ_[p]))
      (c : Fin r → Fin r → σ → ℤ_[p]),
      (∀ x, t (π x) = (p : ℤ_[p])^n • x) ∧
      (∀ y, π (t y) = (p : ℤ_[p])^n • y) ∧
      (LinearMap.ker (torsionReduction (p^n) π)).comap
        (multipleLattice ℤ_[p] (Fin r × Fin d → ℤ_[p]) (p^n)).mkQ = LinearMap.range t ∧
      (∀ z, z ∈ LinearMap.range t ↔ Function.curry z ∈ nearbyPreimage11 N) ∧
      (∀ z, integralBlockAction A (RingHom.id ℤ_[p]) c z = t (α z)) ∧
      (∀ z, Function.curry (integralBlockAction A (RingHom.id ℤ_[p]) c z) ∈ nearbyPreimage11 N) ∧
      (∀ v, Function.curry v ∈ nearbyPreimage11 N →
        ∃ z, integralBlockAction A (RingHom.id ℤ_[p]) c z = (p : ℤ_[p])^(Nat.log p C) • v) := by
  obtain ⟨π,t,α,c,left,right,ker,mark,comp,upper,lower⟩ :=
    quot_iso_joint06 A (curriedLattice p (nearbyPreimage11 N)) iso
  have eq (z : Fin r × Fin d → ℤ_[p]) :
      padicLatticeEquiv p (Fin r × Fin d) z ∈ curriedLattice p (nearbyPreimage11 N) ↔
        Function.curry z ∈ nearbyPreimage11 N := by
    change Function.curry ((padicLatticeEquiv p (Fin r × Fin d)).symm
      (padicLatticeEquiv p (Fin r × Fin d) z)) ∈ nearbyPreimage11 N ↔ _
    rw [Equiv.symm_apply_apply]
  exact ⟨π,t,α,c,left,right,ker,fun z => (mark z).trans (eq z),comp,
    fun z => (eq _).mp (upper z),fun v hv => lower v ((eq v).mpr hv)⟩
#print axioms nearby_preimage_image12
#print axioms nearby_iso_mark12
end Q473Plus.Lie.Nearby
