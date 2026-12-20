import LieActual473Near

namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model

variable {p d r n : ℕ} [Fact p.Prime]

/-- Transport stability of a subgroup of r copies of the reduced Tate lattice.
The same lift acts simultaneously on all copies. -/
theorem reduced_tate_stable_of_image_le
    (U W : Subgroup (Mat d p)ˣ)
    (N : AddSubgroup (Fin r → Fin d → ZMod (p^n)))
    (inc : U.map (Units.map ((PadicInt.toZModPow (p := p) n).mapMatrix
      (m := Fin d)).toMonoidHom) ≤ W.map (Units.map
        ((PadicInt.toZModPow (p := p) n).mapMatrix (m := Fin d)).toMonoidHom))
    (stable : ∀ w ∈ W, ∀ x ∈ N,
      (fun j => w.val.map (PadicInt.toZModPow (p := p) n) *ᵥ x j) ∈ N) :
    ∀ u ∈ U, ∀ x ∈ N,
      (fun j => u.val.map (PadicInt.toZModPow (p := p) n) *ᵥ x j) ∈ N := by
  intro u hu x hx
  let f := PadicInt.toZModPow (p := p) n
  let π := Units.map (f.mapMatrix (m := Fin d)).toMonoidHom
  obtain ⟨w, hw, e⟩ := inc (show π u ∈ U.map π from ⟨u, hu, rfl⟩)
  have h : w.val.map f = u.val.map f := Units.ext_iff.mp e
  change (fun j => u.val.map f *ᵥ x j) ∈ N
  rw [← h]
  exact stable w hw x hx

theorem reduced_tate_stable_iff_of_same_image
    (U W : Subgroup (Mat d p)ˣ)
    (N : AddSubgroup (Fin r → Fin d → ZMod (p^n)))
    (same : U.map (Units.map ((PadicInt.toZModPow (p := p) n).mapMatrix
      (m := Fin d)).toMonoidHom) = W.map (Units.map
        ((PadicInt.toZModPow (p := p) n).mapMatrix (m := Fin d)).toMonoidHom)) :
    (∀ u ∈ U, ∀ x ∈ N,
      (fun j => u.val.map (PadicInt.toZModPow (p := p) n) *ᵥ x j) ∈ N) ↔
    (∀ w ∈ W, ∀ x ∈ N,
      (fun j => w.val.map (PadicInt.toZModPow (p := p) n) *ᵥ x j) ∈ N) :=
  ⟨reduced_tate_stable_of_image_le W U N same.ge,
    reduced_tate_stable_of_image_le U W N same.le⟩

#print axioms reduced_tate_stable_iff_of_same_image
end Q473Plus.Lie.Nearby
