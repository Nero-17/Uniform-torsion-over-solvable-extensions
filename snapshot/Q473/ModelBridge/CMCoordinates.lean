import Q473.ModelBridge.SimpleModule
import Q473.DepthBridge.GroundRepresented

/-! The full rational endomorphism algebra of a simple CM variety. -/

namespace Q473.ModelBridge
open Q473.Variety Q473.DepthBridge

/-- Evaluation at any nonzero rational homology vector embeds the division
algebra into the homology space. -/
theorem division_finrank_le_of_action {D : Type} [DivisionRing D] [CharZero D]
    {n : ℕ} (hn : 0 < n) (ρ : D →+* Module.End ℚ (Fin n → ℚ)) :
    Module.finrank ℚ D ≤ n := by
  letI : Module D (Fin n → ℚ) := Module.compHom _ ρ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : Fin n → ℚ)
  let ev := ((LinearMap.ringLmapEquivSelf D ℕ (Fin n → ℚ)).symm v).restrictScalars ℚ
  have hinj : Function.Injective ev := smul_left_injective D hv
  simpa using LinearMap.finrank_le_finrank_of_injective (f := ev) hinj

private theorem full_commuting_family {D : Type} [DivisionRing D] [CharZero D]
    [FiniteDimensional ℚ D] {n : ℕ} (bound : Module.finrank ℚ D ≤ n)
    (v : Fin n → D) (ind : LinearIndependent ℤ v) (comm : ∀ i j, Commute (v i) (v j)) :
    Module.finrank ℚ D = n ∧ ∀ x y : D, Commute x y := by
  have independent := (LinearIndependent.iff_fractionRing ℤ ℚ).mp ind
  have degree : Module.finrank ℚ D = n :=
    le_antisymm bound (by simpa using independent.fintype_card_le_finrank)
  have span := independent.span_eq_top_of_card_eq_finrank' ((Fintype.card_fin n).trans degree.symm)
  have mem (x : D) : x ∈ Submodule.span ℚ (Set.range v) := by rw [span]; trivial
  refine ⟨degree, fun x y => Commute.span_left ?_ x (mem x)⟩
  rintro _ ⟨i, rfl⟩
  refine Commute.span_right ?_ y (mem y)
  rintro _ ⟨j, rfl⟩
  exact comm i j

namespace SimpleCoordinates

variable {L : Type} [Field L] [IsAlgClosed L] {B : AbelianVariety L}

/-- The commuting independent integral endomorphisms form a rational basis
of the division algebra, so all its elements commute. -/
theorem cm_field (C : SimpleCoordinates B) (h : SimpleCM B) :
    Module.finrank ℚ C.D = 2 * B.dim ∧ ∀ x y : C.D, Commute x y := by
  obtain ⟨simple, e, rep, comm, ind⟩ := h
  let r : Fin (2 * B.dim) → simpleOrder B :=
    fun i => ⟨e i, exists_groundMap (e i) (rep i)⟩
  have hr : LinearIndependent ℤ r := by
    apply LinearIndependent.of_comp (simpleOrder B).subtype.toAddMonoidHom.toIntLinearMap
    exact ind
  have hcomm (i j) : Commute (r i) (r j) := Subtype.ext (comm i j).eq
  have : FiniteDimensional ℚ C.D := Module.Finite.trans C.F C.D
  exact full_commuting_family (division_finrank_le_of_action (Nat.mul_pos (by decide) simple.1)
    C.action) (fun i => C.embed (r i))
    (hr.map' C.embed.toAddMonoidHom.toIntLinearMap (LinearMap.ker_eq_bot.mpr C.injective))
    (fun i j => (hcomm i j).map C.embed)

/-- The resulting number field is the rationalization of the entire
geometric endomorphism order. -/
theorem cm_numberField (C : SimpleCoordinates B) (h : SimpleCM B) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (ι : ↥(simpleOrder B) →+* E),
      Module.finrank ℚ E = 2 * B.dim ∧ Function.Injective ι ∧
      ∀ x : E, ∃ n : ℕ, 0 < n ∧ ∃ r : simpleOrder B, ι r = (n : E) * x := by
  obtain ⟨degree, comm⟩ := C.cm_field h
  let : Field C.D := { C.division with mul_comm := fun x y => (comm x y).eq }
  have : FiniteDimensional ℚ C.D := Module.Finite.trans C.F C.D
  exact ⟨C.D, inferInstance, NumberField.of_module_finite ℚ C.D, C.embed,
    degree, C.injective, C.den⟩

end SimpleCoordinates
end Q473.ModelBridge
