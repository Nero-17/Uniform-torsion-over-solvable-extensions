import FiniteRigidity53

namespace Q473Plus.Cad

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [DistribMulAction G M]

theorem integralConjTower (H : Subgroup G) (h : IsClosed (H : Set G))
    (c : G) (p : ℕ) :
    ∃ (a : Antitone (D H))
      (b : Antitone (D (H.map (MulAut.conj c).toMonoidHom)))
      (f : ∀ n, ↥(fixed53 (M := M) (D H n)) ≃+
        ↥(fixed53 (M := M) (D (H.map (MulAut.conj c).toMonoidHom) n))),
      (∀ n x, (f n x).val = c • x.val) ∧
      (∀ n (k : ℕ) x, (p ^ k : ℕ) • f n x = 0 ↔ (p ^ k : ℕ) • x = 0) ∧
      ∀ i j (ij : i ≤ j) x, f j (fixed53Inclusion _ a ij x) =
        fixed53Inclusion _ b ij (f i x) := by
  let u : M ≃+ M :=
    { toFun := fun x => c • x
      invFun := fun x => c⁻¹ • x
      left_inv := fun x => inv_smul_smul c x
      right_inv := fun x => smul_inv_smul c x
      map_add' := fun x y => smul_add c x y }
  have hc : Continuous (MulAut.conj c : G → G) := by
    change Continuous (fun g : G => c * g * c⁻¹)
    fun_prop
  have hi : Continuous ((MulAut.conj c).symm : G → G) := by
    change Continuous (fun g : G => c⁻¹ * g * c)
    fun_prop
  have hu : ∀ g : G, ∀ x : M, u (g • x) = MulAut.conj c g • u x := by
    intro g x
    change c • g • x = (c * g * c⁻¹) • c • x
    rw [← mul_smul, ← mul_smul, mul_assoc (c * g), inv_mul_cancel, mul_one]
  obtain ⟨a,b,f,hf,hn⟩ := finiteRigidity53 H h (MulAut.conj c) hc hi u hu
  refine ⟨a,b,f,hf,?_,hn⟩
  intro n k x
  rw [← map_nsmul]
  exact ⟨fun hx => (f n).injective (hx.trans (map_zero (f n)).symm),
    fun hx => by rw [hx, map_zero]⟩

end Q473Plus.Cad
