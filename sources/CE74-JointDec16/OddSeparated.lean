import Q473Plus.Surface.PrescribedOdd
import Q473Plus.Layers

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge

/-- Finite p-group quotients separate points. A closed kernel of finite
index is open, so this expresses continuity for discrete targets. -/
def FinitePSeparated (p : ℕ) (H : Type) [Group H] [TopologicalSpace H] : Prop :=
  ∀ x : H, (∀ (T : Type) [Group T] [Finite T], IsPGroup p T →
    ∀ f : H →* T, IsClosed (f.ker : Set H) → f x = 1) → x = 1

theorem finitePSeparated_square {H : Type} [Group H] [TopologicalSpace H]
    [CompactSpace H] [IsTopologicalGroup H] {p : ℕ} (odd : Odd p)
    (sep : FinitePSeparated p H) (x : H) : ∃ y : H, y^2 = x := by
  choose k hk using fun n : ℕ => (show Odd (p ^ n) from odd.pow)
  let v := fun n => x ^ (k n + 1)
  obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (Filter.map v Filter.atTop)
  have hp : MapClusterPt y Filter.atTop v := hy
  refine ⟨y, mul_inv_eq_one.mp (sep (y^2*x⁻¹) ?_)⟩
  intro T inst fin pg f closed
  obtain ⟨j, hj⟩ := pg (f x)
  have hc : IsClosed {z : H | z^2*x⁻¹ ∈ f.ker} :=
    closed.preimage ((continuous_id.pow 2).mul continuous_const)
  change y^2*x⁻¹ ∈ f.ker
  apply hc.mem_of_mapClusterPt hp
  refine Filter.eventually_atTop.2 ⟨j, ?_⟩
  intro n hn
  change (x ^ (k n+1))^2*x⁻¹ ∈ f.ker
  rw [← pow_mul, show (k n+1)*2 = (2*k n+1)+1 by omega, pow_succ,
    mul_assoc, mul_inv_cancel, mul_one, MonoidHom.mem_ker, map_pow, ← hk n,
    ← Nat.add_sub_of_le hn, pow_add, pow_mul, hj, one_pow]

local instance compactSeparatedFour (p : ℕ) [Fact p.Prime] : CompactSpace (standardFour ℤ_[p]) :=
  standard_compact _ (standardFour_dual p)

theorem prescribed_odd_places_separated {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (C : ∀ (l : ℕ) [Fact l.Prime], LayerCoordinates l (Fin 4) A.Points)
    (polar : ∀ (l : ℕ) [Fact l.Prime],
      (LayerCoordinates.representation (Gal K) (C l)).range ≤ standardFour ℤ_[l])
    (image : (fourRepresentation A C polar).range.index = 2)
    (s : Finset ℕ) (odd : ∀ p ∈ s, p.Prime ∧ Odd p)
    (U : ∀ p, Subgroup (fourFactor p)) (op : ∀ p ∈ s, IsOpen (U p : Set (fourFactor p)))
    (pro : ∀ p ∈ s, FinitePSeparated p (U p)) :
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

    have sq : ∀ x : V p, ∃ y : V p, y^2 = x := by
      intro x
      obtain ⟨y,hy⟩ := finitePSeparated_square (odd p hp).2 (pro p hp)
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

theorem prescribed_odd_layers_separated {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (C : ∀ (l : ℕ) [Fact l.Prime], LayerCoordinates l (Fin 4) A.Points)
    (polar : ∀ (l : ℕ) [Fact l.Prime],
      (LayerCoordinates.representation (Gal K) (C l)).range ≤ standardFour ℤ_[l])
    (image : (fourRepresentation A C polar).range.index = 2)
    (s : Finset ℕ) (odd : ∀ p ∈ s, p.Prime ∧ Odd p)
    (U : ∀ p, Subgroup (fourFactor p)) (op : ∀ p ∈ s, IsOpen (U p : Set (fourFactor p)))
    (pro : ∀ p ∈ s, FinitePSeparated p (U p)) :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      (∀ p ∈ s, E.fixingSubgroup.map ((Pi.evalMonoidHom fourFactor p).comp
        (adelicFourDual.toMonoidHom.comp (fourRepresentation A C polar))) = U p) ∧
      ∃ (_ : NumberField ↥E) (B : PullbackModel A (baseSpecMap E)),
        ∀ (h l : ℕ) [Fact l.Prime], l ∉ s →
          ∀ x : torsionOver B.variety (solvableLayer ↥E h), l • x = 0 → x = 0 := by
  obtain ⟨E,fin,images,away⟩ := prescribed_odd_places_separated A C polar image s odd U op pro
  letI : NumberField ↥E := NumberField.of_module_finite K E
  obtain ⟨B⟩ := exists_pullback_model A (baseSpecMap E)
  refine ⟨E,fin,images,inferInstance,B,?_⟩
  intro h l hl out x hx
  let f := (layers B.variety h).subtype.comp (layerEquiv B.variety h).symm.toAddMonoidHom
  have inj : Function.Injective f :=
    Subtype.val_injective.comp (layerEquiv B.variety h).symm.injective
  apply inj
  rw [map_zero]
  exact away B l out (f x) (by rw [← map_nsmul, hx, map_zero])

end Q473Plus.Surface

