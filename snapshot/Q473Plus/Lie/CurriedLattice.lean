import Q473Plus.Lie.SandwichImage
import Q473.Limit.PadicBlocks
import Q473.DepthBridge.GLAction
namespace Q473Plus.Lie.Nearby
open Q473.Limit Matrix
variable {p n r k : ℕ} [Fact p.Prime]
theorem curried_reduction (W : AddSubgroup (Fin r → Fin n → ℤ_[p]))
    (full : ∀ x : Fin r → Fin n → ℤ_[p], (p : ℤ_[p])^k • x ∈ W) :
    ∃ V : AddSubgroup (Fin r × Fin n → ZMod (p ^ k)),
      ∀ x, padicReduction p (Fin r × Fin n) k x ∈ V ↔ x ∈ curriedLattice p W := by
  let π : (Fin r → Fin n → ℤ_[p]) →+ (Fin r × Fin n → ZMod (p ^ k)) :=
    { toFun := fun x i => PadicInt.toZModPow k (x i.1 i.2)
      map_zero' := funext fun _ => map_zero _
      map_add' := fun x y => funext fun _ => map_add _ _ _ }
  refine ⟨W.map π,fun x => ?_⟩
  let z := Function.curry ((padicLatticeEquiv p (Fin r × Fin n)).symm x)
  change π z ∈ W.map π ↔ z ∈ W
  refine ⟨?_,fun hz => ⟨z,hz,rfl⟩⟩
  rintro ⟨y,hy,eq⟩
  have div (i : Fin r) (j : Fin n) : (p : ℤ_[p])^k ∣ z i j - y i j := by
    have h : PadicInt.toZModPow k (z i j) = PadicInt.toZModPow k (y i j) := congrFun eq.symm (i,j)
    rwa [← sub_eq_zero,← map_sub,← RingHom.mem_ker,PadicInt.ker_toZModPow,
      Ideal.mem_span_singleton] at h
  choose w hw using div
  have e : z - y = (p : ℤ_[p])^k • w := funext fun i => funext fun j => hw i j
  have hs : z - y ∈ W := by rw [e]; exact full w
  simpa only [sub_add_cancel] using W.add_mem hs hy
theorem curried_stable (W : AddSubgroup (Fin r → Fin n → ℤ_[p]))
    (g : GeneralLinearGroup (Fin n) ℤ_[p])
    (stable : ∀ x ∈ W, (fun i => g.val *ᵥ x i) ∈ W) :
    letI := padicBlockAction p (Fin n) (GeneralLinearGroup (Fin n) ℤ_[p]) r
    Set.MapsTo (g • ·) (curriedLattice p W) (curriedLattice p W) := by
  letI := padicBlockAction p (Fin n) (GeneralLinearGroup (Fin n) ℤ_[p]) r
  intro x hx
  exact stable _ hx
end Q473Plus.Lie.Nearby
