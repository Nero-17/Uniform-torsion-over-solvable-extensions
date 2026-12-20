import NearbyBasis

namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model

variable {p d r n : ℕ} [Fact p.Prime]

theorem nearby_quotient_eq_iff (x y : Fin r → Fin d → ℤ_[p]) :
    (fun j i => PadicInt.toZModPow (p := p) n (x j i)) =
      (fun j i => PadicInt.toZModPow (p := p) n (y j i)) ↔
    ∀ j i, (p : ℤ_[p])^n ∣ x j i - y j i := by
  simp only [funext_iff]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro i
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]

theorem nearby_quotient_kernel (x : Fin r → Fin d → ℤ_[p]) :
    (fun j i => PadicInt.toZModPow (p := p) n (x j i)) = 0 ↔
      ∀ j i, (p : ℤ_[p])^n ∣ x j i := by
  change (fun j i => PadicInt.toZModPow (p := p) n (x j i)) =
    (fun _ : Fin r => fun _ : Fin d => (0 : ZMod (p^n))) ↔ _
  simpa only [Pi.zero_apply, map_zero, sub_zero] using
    (nearby_quotient_eq_iff (n := n) x 0)

theorem nearby_quotient_stable_of_inclusion
    {O : Type} [CommRing O] [Algebra ℤ_[p] O]
    (β : Module.Basis (Fin r) ℤ_[p] O)
    (U W : Subgroup (Mat d p)ˣ)
    (inc : U.map (Units.map ((PadicInt.toZModPow (p := p) n).mapMatrix
      (m := Fin d)).toMonoidHom) ≤ W.map (Units.map
        ((PadicInt.toZModPow (p := p) n).mapMatrix (m := Fin d)).toMonoidHom))
    (v : Fin d → O)
    (eigen : ∀ w ∈ W, ∃ z : O, w.val.map (algebraMap ℤ_[p] O) *ᵥ v = z • v) :
    ∃ N : AddSubgroup (Fin r → Fin d → ZMod (p^n)),
      (∀ x : Fin r → Fin d → ℤ_[p],
        (fun j i => PadicInt.toZModPow (p := p) n (x j i)) ∈ N ↔
        ∃ a : O, ∀ j i, (p : ℤ_[p])^n ∣ β.equivFun (a * v i) j - x j i) ∧
      ∀ u ∈ U, ∀ x ∈ N,
        (fun j => u.val.map (PadicInt.toZModPow (p := p) n) *ᵥ x j) ∈ N := by
  obtain ⟨N, mem, stable⟩ := integral_basis_eigenline_stable (n := n) β W W rfl v eigen
  refine ⟨N, ?_, reduced_tate_stable_of_image_le U W N inc stable⟩
  intro x
  rw [mem]
  apply exists_congr
  intro a
  exact nearby_quotient_eq_iff (n := n) (fun j i => β.equivFun (a * v i) j) x

#print axioms nearby_quotient_kernel
#print axioms nearby_quotient_stable_of_inclusion
end Q473Plus.Lie.Nearby

