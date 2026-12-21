import Q473Plus.Lie.NearbyForbid
import NearbyStable

namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model

theorem integral_basis_eigenline_stable {p d r n : ℕ} [Fact p.Prime]
    {O : Type} [CommRing O] [Algebra ℤ_[p] O]
    (β : Module.Basis (Fin r) ℤ_[p] O)
    (U W : Subgroup (Mat d p)ˣ)
    (same : U.map (Units.map ((PadicInt.toZModPow (p := p) n).mapMatrix
      (m := Fin d)).toMonoidHom) = W.map (Units.map
        ((PadicInt.toZModPow (p := p) n).mapMatrix (m := Fin d)).toMonoidHom))
    (v : Fin d → O)
    (eigen : ∀ w ∈ W, ∃ z : O, w.val.map (algebraMap ℤ_[p] O) *ᵥ v = z • v) :
    ∃ N : AddSubgroup (Fin r → Fin d → ZMod (p^n)),
      (∀ x, x ∈ N ↔ ∃ a : O, (fun j i =>
        PadicInt.toZModPow (p := p) n (β.equivFun (a * v i) j)) = x) ∧
      ∀ u ∈ U, ∀ x ∈ N,
        (fun j => u.val.map (PadicInt.toZModPow (p := p) n) *ᵥ x j) ∈ N := by
  let f := PadicInt.toZModPow (p := p) n
  let F : O →+ (Fin r → Fin d → ZMod (p^n)) :=
    { toFun := fun a j i => f (β.equivFun (a * v i) j)
      map_zero' := by funext j i; simp
      map_add' := by intro a b; funext j i; simp [add_mul] }
  refine ⟨F.range, fun _ => Iff.rfl, ?_⟩
  apply (reduced_tate_stable_iff_of_same_image U W F.range same).mpr
  intro w hw x hx
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨z, hz⟩ := eigen w hw
  refine ⟨a * z, ?_⟩
  funext j i
  change f (β.equivFun (a * z * v i) j) =
    (w.val.map f *ᵥ (fun k => f (β.equivFun (a * v k) j))) i
  have h : (w.val.map (algebraMap ℤ_[p] O) *ᵥ v) i = z * v i :=
    congrFun hz i
  rw [mul_assoc, ← h]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, map_sum,
    Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_left_comm a, ← Algebra.smul_def, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]

#print axioms integral_basis_eigenline_stable
end Q473Plus.Lie.Nearby
