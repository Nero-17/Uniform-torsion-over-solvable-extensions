import s05_r1440_shear_columns
import s05_r1440_double_basis
import s05_r1440_matrix_range
import s05_kernel_pair_b

noncomputable section
namespace Q473.CE74.ShearIndex1440
open SatReduce ShearColumns1440 Minor1440 KernelPairB

variable {E : Type*} [Ring E] (O : Submodule ℤ E)

abbrev Block := (O.prod O).toAddSubgroup

def pack : (O × O) ≃+ ↥(Block O) where
  toFun x := ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
  invFun y := (⟨y.val.1, y.property.1⟩, ⟨y.val.2, y.property.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def shear (z w : E) : ((O × O) × (O × O)) →ₗ[ℤ] E × E :=
  let inc := O.subtype.prodMap O.subtype
  inc.comp (LinearMap.snd ℤ (O × O) (O × O)) -
    (Z z w).comp (inc.comp (LinearMap.fst ℤ (O × O) (O × O)))

theorem same_image (z w : E) (p : ℕ) :
    Set.range (actualSq (shear O z w) p) =
      Set.range (reduction (Block O) (Z z w).toAddMonoidHom p) := by
  let e := (pack O).prodCongr (pack O)
  have he (x : (O × O) × (O × O)) :
      reduction (Block O) (Z z w).toAddMonoidHom p (e x) =
        actualSq (shear O z w) p x := rfl
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨e x, he x⟩
  · rintro ⟨x, rfl⟩
    exact ⟨e.symm x, (he _).symm.trans (congrArg
      (reduction (Block O) (Z z w).toAddMonoidHom p) (e.apply_symm_apply x))⟩

theorem shear_index {i m n : ℕ} (a : Module.Basis (Fin m) ℤ E)
    (b : Module.Basis (Fin i) ℤ O) (one : (1 : E) ∈ O)
    (sat : ∀ (t : ℤ), t ≠ 0 → ∀ x : E, t • x ∈ O → x ∈ O)
    (B : Module.Basis (Fin n) ℤ (E ⧸ O)) (k : Fin n)
    (z : E) (hz : O.mkQ z = B k) (w : E) (p : ℕ) [Fact p.Prime] :
    let f := shear O z w
    let S := Submodule.span (ZMod p) (Set.range (actual f p))
    let g := reduction (Block O) (Z z w).toAddMonoidHom p
    FiniteDimensional (ZMod p) S ∧
      2*i+1 ≤ Module.finrank (ZMod p) S ∧
      Set.range (actualSq f p) = Set.range g ∧
      g.ker.index = Nat.card (Set.range (actualSq f p)) ∧
      p^(4*i+2) ≤ g.ker.index ∧ ∃ t : ℕ, g.ker.index = p^t := by
  intro f S g
  obtain ⟨d, _, _⟩ := double_basis p b
  obtain ⟨c, _, _⟩ := double_basis p a
  letI := c.finiteDimensional_of_finite
  have hp : p.Prime := Fact.out
  let v : Fin (2*i+1) → ((E ⧸ multiples E p) × (E ⧸ multiples E p)) :=
    Fin.cons ((multiples E p).mkQ z, 0) (fun j => reduceDouble p O (d j))
  obtain ⟨hi, hw⟩ := columns O one sat B k z hz w i p hp d
  have hv (j : Fin (2*i+1)) : v j ∈ S := by
    obtain ⟨x,y,hxy⟩ := hw j
    exact Submodule.subset_span (show v j ∈ Set.range (actual f p) from ⟨(x,y), hxy⟩)
  let u : Fin (2*i+1) → S := fun j => ⟨v j, hv j⟩
  have hu : LinearIndependent (ZMod p) u := by
    apply LinearIndependent.of_comp S.subtype
    exact hi
  have hr : 2*i+1 ≤ Module.finrank (ZMod p) S := by
    simpa only [Fintype.card_fin] using hu.fintype_card_le_finrank
  let bb := (b.prod b).reindex (doubleIndex i)
  let dom := (bb.prod bb).reindex (doubleIndex (2*i))
  let cod := (a.prod a).reindex (doubleIndex m)
  obtain ⟨_, hl, ht⟩ := matrix_range p dom cod f
  have he : Set.range (actualSq f p) = Set.range g := same_image O z w p
  have hind : g.ker.index = Nat.card (Set.range (actualSq f p)) := by
    rw [he]
    exact scaled_index (Block O) (Z z w).toAddMonoidHom p
  refine ⟨inferInstance, hr, he, hind, ?_, ?_⟩
  · rw [hind]
    exact le_trans (pow_le_pow_right₀ hp.one_le
      (show 4*i+2 ≤ 2 * Module.finrank (ZMod p) S by omega)) hl
  · rw [hind]
    exact ht

end Q473.CE74.ShearIndex1440
