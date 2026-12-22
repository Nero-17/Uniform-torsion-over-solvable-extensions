import Q473Plus.Surface.AdelicDualIndex
namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
open scoped commutatorElement
noncomputable section

/-- Presentation of a pro-p group by a separating descending sequence
of kernels of continuous maps to finite p-groups. -/
def ProPrimeTower (p : ℕ) (H : Type) [Group H] [TopologicalSpace H] : Prop :=
  ∃ (T : ℕ → Type) (_ : ∀ j, Group (T j)) (π : ∀ j, H →* T j),
    (∀ j, Finite (T j)) ∧ (∀ j, IsPGroup p (T j)) ∧
    (∀ j, IsClosed ((π j).ker : Set H)) ∧ (Antitone fun j => (π j).ker) ∧
    ∀ x, (∀ j, π j x = 1) → x = 1

local instance compactFourLocal (p : ℕ) [Fact p.Prime] : CompactSpace (standardFour ℤ_[p]) :=
  standard_compact _ (standardFour_dual p)

def localDual (p : ℕ) : fourFactor p ≃* fourFactor p where
  toFun g h := letI := h.down; fourDual p (g h)
  invFun g h := letI := h.down; (fourDual p).symm (g h)
  left_inv g := by funext h; let := h.down; exact (fourDual p).symm_apply_apply _
  right_inv g := by funext h; let := h.down; exact (fourDual p).apply_symm_apply _
  map_mul' g k := by funext h; let := h.down; exact map_mul (fourDual p) _ _

theorem localDual_continuous (p : ℕ) : Continuous (localDual p) := by
  refine continuous_pi fun h => ?_
  let := h.down
  exact ((matrixInverseTranspose_continuous (Fin 4) ℤ_[p]).comp
    (continuous_subtype_val.comp (continuous_apply h))).subtype_mk _

theorem prescribed_odd_places {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (C : ∀ (l : ℕ) [Fact l.Prime], LayerCoordinates l (Fin 4) A.Points)
    (polar : ∀ (l : ℕ) [Fact l.Prime],
      (LayerCoordinates.representation (Gal K) (C l)).range ≤ standardFour ℤ_[l])
    (image : (fourRepresentation A C polar).range.index = 2)
    (s : Finset ℕ) (odd : ∀ p ∈ s, p.Prime ∧ Odd p)
    (U : ∀ p, Subgroup (fourFactor p)) (op : ∀ p ∈ s, IsOpen (U p : Set (fourFactor p)))
    (pro : ∀ p ∈ s, ProPrimeTower p (U p)) :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      (∀ p ∈ s, E.fixingSubgroup.map ((Pi.evalMonoidHom fourFactor p).comp
        (adelicFourDual.toMonoidHom.comp (fourRepresentation A C polar))) = U p) ∧
      ∀ [NumberField ↥E] (B : PullbackModel A (baseSpecMap E)),
        ∀ (l : ℕ) [Fact l.Prime], l ∉ s → ∀ x : SolTorsion B.variety, l • x = 0 → x = 0 := by
  let ρ := fourRepresentation A C polar
  let V := fun p => (U p).comap (localDual p).toMonoidHom
  have opened : ∀ p ∈ s, IsOpen (V p : Set (fourFactor p)) :=
    fun p hp => (op p hp).preimage (localDual_continuous p)
  let H := restrictAt ρ s V
  let D : OpenSubgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :=
    ⟨H,restrictAt_open ρ (four_continuous A C polar) s V opened⟩
  let E := IntermediateField.fixedField H
  have eq : E.fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField (⟨H,D.isClosed⟩ : ClosedSubgroup _)
  refine ⟨E,(InfiniteGalois.isOpen_iff_finite E).mp ?_,?_,?_⟩
  · rw [eq]; exact D.isOpen
  · intro p hp
    let : Fact p.Prime := ⟨(odd p hp).1⟩
    let W : OpenSubgroup (fourFactor p) := ⟨U p,op p hp⟩
    let : CompactSpace (U p) := isCompact_iff_compactSpace.mp W.isClosed.isCompact
    obtain ⟨T,gr,π,_,pg,closed,anti,sep⟩ := pro p hp
    have sq : ∀ x : V p, ∃ y : V p, y^2 = x := by
      intro x
      obtain ⟨y,hy⟩ := proOdd_square (odd p hp).2 π pg closed anti sep
        (⟨localDual p x.val,x.property⟩ : U p)
      refine ⟨⟨(localDual p).symm y.val,?_⟩,?_⟩
      · change localDual p ((localDual p).symm y.val) ∈ U p
        simp
      · apply Subtype.ext
        apply (localDual p).injective
        change localDual p (((localDual p).symm y.val)^2) = _
        rw [map_pow, MulEquiv.apply_symm_apply]
        exact congrArg Subtype.val hy
    rw [eq]
    change H.map ((localDual p).toMonoidHom.comp ((Pi.evalMonoidHom fourFactor p).comp ρ)) = _
    rw [← Subgroup.map_map,show H.map ((Pi.evalMonoidHom fourFactor p).comp ρ) = V p from
      restrictAt_exact ρ image s V p hp sq]
    exact Subgroup.map_comap_eq_self_of_surjective (localDual p).surjective _
  · intro inst B l hl out
    apply no_other_prime ρ E B (residual_of_standard ρ (four_place A C polar l))
    rw [eq]
    exact restrictAt_comm ρ image s V l out
end
end Q473Plus.Surface

