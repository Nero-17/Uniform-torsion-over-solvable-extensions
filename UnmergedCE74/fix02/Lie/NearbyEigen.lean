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
      map_add' := by intros; funext j i; simp [add_mul]
      map_smul' := by intros; funext j i; simp [smul_mul_assoc] }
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
theorem integral_eigenline_stable {p d r n : ℕ} [Fact p.Prime]
    {O A : Type} [CommRing O] [CommRing A] [Algebra (ZMod (p^n)) A]
    (ι : ℤ_[p] →+* O) (q : O →+* A)
    (compat : ∀ b, q (ι b) =
      algebraMap (ZMod (p^n)) A (PadicInt.toZModPow (p := p) n b))
    (e : A ≃ₗ[ZMod (p^n)] (Fin r → ZMod (p^n)))
    (U W : Subgroup (Mat d p)ˣ)
    (same : U.map (Units.map ((PadicInt.toZModPow (p := p) n).mapMatrix
      (m := Fin d)).toMonoidHom) = W.map (Units.map
        ((PadicInt.toZModPow (p := p) n).mapMatrix (m := Fin d)).toMonoidHom))
    (v : Fin d → O)
    (eigen : ∀ w ∈ W, ∃ z : O, w.val.map ι *ᵥ v = z • v) :
    ∃ N : Submodule (ZMod (p^n)) (Fin r → Fin d → ZMod (p^n)),
      (∀ x, x ∈ N ↔ ∃ a : A, (fun j i => e (a * q (v i)) j) = x) ∧
      ∀ u ∈ U, ∀ x ∈ N,
        (fun j => u.val.map (PadicInt.toZModPow (p := p) n) *ᵥ x j) ∈ N := by
  refine reduced_eigenline_stable e U W same (fun i => q (v i)) ?_
  intro w hw
  obtain ⟨z, hz⟩ := eigen w hw
  refine ⟨q z, ?_⟩
  funext i
  have eq : (w.val.map ι *ᵥ v) i = z * v i := congrFun hz i
  change _ = q z * q (v i)
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, compat]
    using congrArg q eq

#print axioms integral_eigenline_stable
end Q473Plus.Lie.Nearby

