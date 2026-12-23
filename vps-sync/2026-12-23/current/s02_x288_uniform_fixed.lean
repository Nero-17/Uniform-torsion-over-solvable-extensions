import s02_x288_tensor_coordinates
import Q473Plus.Exact.CharacterFixed

namespace Q473.CE74.Tensor288
open scoped TensorProduct
open Q473Plus.Exact
noncomputable section

variable {p m : ℕ} [Fact p.Prime] {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]
  (b : Module.Basis (Fin m) ℤ_[p] T) (G : Subgroup (T ≃ₗ[ℤ_[p]] T))

abbrev TensorSpace (p : ℕ) [Fact p.Prime] (T : Type*) [AddCommGroup T]
    [Module ℤ_[p] T] := (ℚ_[p] ⊗[ℤ_[p]] T) ⧸ lattice ℚ_[p] ℤ_[p] T

def representation : G →* Matrix.GeneralLinearGroup (Fin m) ℤ_[p] :=
  (Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ_[p] T).symm.toMonoidHom.comp G.subtype)

abbrev imageGroup := (representation b G).range

def tensorFixed (h : ℕ) : AddSubgroup (TensorSpace p T) where
  carrier := {x | ∀ g ∈ Subgroup.derivedSeries G h, action ℚ_[p] g.val x = x}
  zero_mem' := by intro g _; exact map_zero _
  add_mem' := by
    intro x y hx hy g hg
    rw [map_add, hx g hg, hy g hg]
  neg_mem' := by
    intro x hx g hg
    rw [map_neg, hx g hg]

def represents (E : TensorSpace p T ≃ₗ[ℤ_[p]] (Fin m → PadicCharacters p)) : Prop :=
  ∀ x i, E ((lattice ℚ_[p] ℤ_[p] T).mkQ x) i =
    (integers ℚ_[p] ℤ_[p]).mkQ ((b.baseChange ℚ_[p]).repr x i)

theorem common :
    ∃! E : TensorSpace p T ≃ₗ[ℤ_[p]] (Fin m → PadicCharacters p),
      represents b E ∧ ∀ (g : T ≃ₗ[ℤ_[p]] T) y i,
      E (action ℚ_[p] g y) i = ∑ j, LinearMap.toMatrix b b g.toLinearMap i j • E y j := by
  obtain ⟨E, hE, _⟩ := padic_coordinates b 1
  have uniq (F : TensorSpace p T ≃ₗ[ℤ_[p]] (Fin m → PadicCharacters p))
      (hF : represents b F) : F = E := by
    apply LinearEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := (lattice ℚ_[p] ℤ_[p] T).mkQ_surjective y
    exact funext fun i => (hF x i).trans (hE x i).symm
  refine ⟨E, ⟨hE, ?_⟩, fun F h => uniq F h.1⟩
  intro g
  obtain ⟨F, hF, hg⟩ := padic_coordinates b g
  rw [← uniq F hF]
  exact hg

theorem fixed_equivalences :
    ∃ E : TensorSpace p T ≃ₗ[ℤ_[p]] (Fin m → PadicCharacters p), represents b E ∧
      ∀ h, ∃ e : tensorFixed G h ≃+ characterFixed (imageGroup b G) h,
        ∀ x, (e x).val = E x.val := by
  obtain ⟨E, ⟨hE, equiv⟩, _⟩ := common b
  refine ⟨E, hE, ?_⟩
  intro h
  let f : G →* imageGroup b G := (representation b G).rangeRestrict
  have fs : Function.Surjective f := (representation b G).rangeRestrict_surjective
  have levels := Subgroup.map_derivedSeries_eq fs h
  have row (g : G) (x : TensorSpace p T) :
      E (action ℚ_[p] g.val x) = (fun i => ∑ j, (f g).val.val i j • E x j) :=
    funext (equiv g.val x)
  have mem (x : TensorSpace p T) :
      x ∈ tensorFixed G h ↔ E x ∈ characterFixed (imageGroup b G) h := by
    constructor
    · intro hx k hk
      rw [← levels] at hk
      obtain ⟨g, hg, rfl⟩ := hk
      exact (row g x).symm.trans (congrArg E (hx g hg))
    · intro hx g hg
      have hk : f g ∈ Subgroup.derivedSeries (imageGroup b G) h := by
        rw [← levels]
        exact ⟨g, hg, rfl⟩
      exact E.injective ((row g x).trans (hx (f g) hk))
  let e : tensorFixed G h ≃+ characterFixed (imageGroup b G) h :=
    { toFun := fun x => ⟨E x.val, (mem _).mp x.property⟩
      invFun := fun y => ⟨E.symm y.val, (mem _).mpr (by
        rw [E.apply_symm_apply]
        exact y.property)⟩
      left_inv := fun x => Subtype.ext (E.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (E.apply_symm_apply y.val)
      map_add' := fun x y => Subtype.ext (map_add E x.val y.val) }
  exact ⟨e, fun _ => rfl⟩

theorem transfer :
    ((∀ h, Finite (tensorFixed G h)) →
      ∀ h, Finite (characterFixed (imageGroup b G) h)) ∧
    (∀ (h : ℕ) (a : Fin m → ℕ),
      Nonempty (characterFixed (imageGroup b G) h ≃+ (∀ i, ZMod (p ^ a i))) →
      Nonempty (tensorFixed G h ≃+ (∀ i, ZMod (p ^ a i)))) := by
  obtain ⟨_, _, es⟩ := fixed_equivalences b G
  constructor
  · intro fin h
    letI := fin h
    obtain ⟨e, _⟩ := es h
    exact Finite.of_surjective _ e.surjective
  · rintro h a ⟨d⟩
    obtain ⟨e, _⟩ := es h
    exact ⟨e.trans d⟩

end
end Q473.CE74.Tensor288
