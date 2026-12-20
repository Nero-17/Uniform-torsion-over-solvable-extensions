import FiniteRigidity53

namespace Q473Plus.Cad

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [DistribMulAction G M]

/-- The same change of basis acts on every fixed subgroup and intertwines
all transition inclusions. No independent choice of a layer isomorphism. -/
theorem conjugateTowerTate9 (H : Subgroup G) (h : IsClosed (H : Set G)) (c : G) :
    ∃ (a : Antitone (D H)) (b : Antitone (D (H.map (MulAut.conj c).toMonoidHom)))
      (f : ∀ n, ↥(fixed53 (M := M) (D H n)) ≃+
        ↥(fixed53 (M := M) (D (H.map (MulAut.conj c).toMonoidHom) n))),
      (∀ n x, (f n x).val = c • x.val) ∧
      ∀ i j (ij : i ≤ j) x, f j (fixed53Inclusion _ a ij x) =
        fixed53Inclusion _ b ij (f i x) := by
  let u : M ≃+ M :=
    { toFun := fun x => c • x
      invFun := fun x => c⁻¹ • x
      left_inv := fun x => inv_smul_smul c x
      right_inv := fun x => smul_inv_smul c x
      map_add' := fun x y => smul_add c x y }
  have he : Continuous (MulAut.conj c : G → G) := by
    change Continuous (fun g : G => c * g * c⁻¹)
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hi : Continuous ((MulAut.conj c).symm : G → G) := by
    change Continuous (fun g : G => c⁻¹ * g * c)
    exact (continuous_const.mul continuous_id).mul continuous_const
  apply finiteRigidity53 H h (MulAut.conj c) he hi u
  intro g x
  change c • (g • x) = (c * g * c⁻¹) • (c • x)
  rw [mul_smul (c * g), inv_smul_smul, mul_smul]

end Q473Plus.Cad
