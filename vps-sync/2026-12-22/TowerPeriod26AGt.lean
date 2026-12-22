import TowerCad20Transfer

namespace Q473Plus.Cad

theorem cad_twisted_local_of_chart_sums
    {k F ι : Type} [Field k] [Field F] [Algebra k F]
    {n m : ℕ} (x : ι → F) (v : CadForm k F n m)
    (charts : ∀ a, x a ≠ 0 →
      ∃ (r : ℕ) (c : Fin r → cadAffineRing k x a)
        (t : Fin r → ↥(Set.range (cadLocalTensor k (cadAffineRing k x a) n m))),
        x a • v = ∑ i, c i • (t i).val) :
    cadTwistedLocal x v := by
  intro a ha
  obtain ⟨r, c, t, he⟩ := charts a ha
  rw [he]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ (c i) (Submodule.subset_span (t i).property)

end Q473Plus.Cad
