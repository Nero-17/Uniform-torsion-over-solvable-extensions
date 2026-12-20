import NearbyStable

namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model

theorem reduced_eigenline_stable {p d r n : ℕ} [Fact p.Prime]
    {A : Type} [CommRing A] [Algebra (ZMod (p^n)) A]
    (e : A ≃ₗ[ZMod (p^n)] (Fin r → ZMod (p^n)))
    (U W : Subgroup (Mat d p)ˣ)
    (same : U.map (Units.map ((PadicInt.toZModPow (p := p) n).mapMatrix
      (m := Fin d)).toMonoidHom) = W.map (Units.map
        ((PadicInt.toZModPow (p := p) n).mapMatrix (m := Fin d)).toMonoidHom))
    (v : Fin d → A)
    (eigen : ∀ w ∈ W, ∃ z : A,
      ((w.val.map (PadicInt.toZModPow (p := p) n)).map
        (algebraMap (ZMod (p^n)) A)) *ᵥ v = z • v) :
    ∃ N : Submodule (ZMod (p^n)) (Fin r → Fin d → ZMod (p^n)),
      (∀ x, x ∈ N ↔ ∃ a : A, (fun j i => e (a * v i) j) = x) ∧
      ∀ u ∈ U, ∀ x ∈ N,
        (fun j => u.val.map (PadicInt.toZModPow (p := p) n) *ᵥ x j) ∈ N := by
  let F : A →ₗ[ZMod (p^n)] (Fin r → Fin d → ZMod (p^n)) :=
    { toFun := fun a j i => e (a * v i) j
      map_add' := by intros; ext; simp [add_mul]
      map_smul' := by intros; ext; simp [smul_mul_assoc] }
  refine ⟨LinearMap.range F, fun _ => Iff.rfl, ?_⟩
  apply (reduced_tate_stable_iff_of_same_image U W (LinearMap.range F).toAddSubgroup same).mpr
  intro w hw x hx
  obtain ⟨a, rfl⟩ := (show x ∈ LinearMap.range F from hx)
  obtain ⟨z, hz⟩ := eigen w hw
  refine ⟨a * z, ?_⟩
  funext j i
  let B := w.val.map (PadicInt.toZModPow (p := p) n)
  change e (a * z * v i) j = (B *ᵥ (fun k => e (a * v k) j)) i
  have h : (B.map (algebraMap (ZMod (p^n)) A) *ᵥ v) i = z * v i :=
    congrFun hz i
  rw [mul_assoc, ← h]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, map_sum,
    Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_left_comm a, ← Algebra.smul_def, map_smul]
  rfl

#print axioms reduced_eigenline_stable
end Q473Plus.Lie.Nearby
