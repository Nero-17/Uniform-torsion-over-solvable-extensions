import TowerCad20Arithmetic

namespace Q473Plus.Cad

/-- A single nonzero section of mK-H. On the chart X_b ≠ 0 its
untwisted local expression represents X_b times the generic section.
Multiplication by the regular functions X_j/X_b gives every chosen section. -/
theorem cad_general_of_twisted_section
    {k F ι : Type} [Field k] [Field F] [Algebra k F] [Finite ι]
    {n m : ℕ} (x : ι → F) (b₀ : ι) (hb₀ : x b₀ ≠ 0)
    (indices : Fin n → ι)
    (ht : IsTranscendenceBasis k (fun j => x (indices j) / x b₀))
    (v : CadForm k F n m) (hv : v ≠ 0)
    (hs : ∀ b, x b ≠ 0 →
      x b • v ∈ Submodule.span (cadAffineRing k x b)
        (Set.range (cadLocalTensor k (cadAffineRing k x b) n m))) :
    cadGeneralType k F n := by
  let J : Fin (n+1) → ι := Fin.cons b₀ indices
  have hx : x ≠ 0 := fun he => hb₀ (congrFun he b₀)
  refine cad_general_type_of_spans x hx _ ht v hv (fun i => x (J i))
    (by simpa [J] using hb₀) ?_ ?_
  · simpa [J] using ht.1
  intro b hb j
  let R := cadAffineRing k x b
  let W := Submodule.span R (Set.range (cadLocalTensor k R n m))
  have hmem : x (J j) / x b ∈ R :=
    Subring.subset_closure (Or.inr ⟨J j, rfl⟩)
  let a : R := ⟨x (J j) / x b, hmem⟩
  have h := W.smul_mem a (hs b hb)
  rw [← IsScalarTower.algebraMap_smul F a (x b • v)] at h
  change (x (J j) / x b) • (x b • v) ∈ W at h
  rw [← mul_smul, div_mul_cancel₀ _ hb] at h
  exact h

end Q473Plus.Cad
