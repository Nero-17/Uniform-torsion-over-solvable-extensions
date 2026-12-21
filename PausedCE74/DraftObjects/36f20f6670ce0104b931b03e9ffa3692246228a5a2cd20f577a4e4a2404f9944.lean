import Q473Plus.Cad.FramedSpectrum

namespace Q473Plus.Cad

variable {H X Y : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [TopologicalSpace Y]

/-- Work inside the monodromy group H with its own topology. -/
theorem frame_open_iff473 (L : Subgroup H) (a : H) :
    IsOpen (↑(L.map (MulAut.conj a).toMonoidHom) : Set H) ↔ IsOpen (L : Set H) := by
  have eq : (↑(L.map (MulAut.conj a).toMonoidHom) : Set H) =
      (fun x => a⁻¹ * x * a) ⁻¹' (L : Set H) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change a⁻¹ * (a * y * a⁻¹) * a ∈ L
      simpa [mul_assoc] using hy
    · intro hx
      refine ⟨a⁻¹ * x * a, hx, ?_⟩
      change a * (a⁻¹ * x * a) * a⁻¹ = x
      simp [mul_assoc]
  rw [eq]
  constructor
  · intro h
    have hc : Continuous (fun x : H => a * x * a⁻¹) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have e : (fun x : H => a * x * a⁻¹) ⁻¹'
        ((fun x => a⁻¹ * x * a) ⁻¹' (L : Set H)) = (L : Set H) := by
      ext x
      simp [mul_assoc]
    rw [← e]
    exact h.preimage hc
  · exact fun h => h.preimage ((continuous_const.mul continuous_id).mul continuous_const)

theorem frame_index473 (L : Subgroup H) (a : H) :
    (L.map (MulAut.conj a).toMonoidHom).index = L.index :=
  Subgroup.index_map_equiv (H := L) (MulAut.conj a)

theorem frame_bad_points473 (pt : X → Y) (L : X → Subgroup H)
    (a : X → H) (P : X → Prop) :
    pt '' {z | ¬ IsOpen (↑((L z).map (MulAut.conj (a z)).toMonoidHom) : Set H) ∧ P z} =
      pt '' {z | ¬ IsOpen (L z : Set H) ∧ P z} := by
  simp only [frame_open_iff473]

theorem frame_bad_closure473 (pt : X → Y) (L : X → Subgroup H)
    (a : X → H) (P : X → Prop) :
    closure (pt '' {z | ¬ IsOpen (↑((L z).map (MulAut.conj (a z)).toMonoidHom) : Set H) ∧ P z}) =
      closure (pt '' {z | ¬ IsOpen (L z : Set H) ∧ P z}) :=
  congrArg closure (frame_bad_points473 pt L a P)

end Q473Plus.Cad
