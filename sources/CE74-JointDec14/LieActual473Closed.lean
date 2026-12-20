import LieActual473Depth

namespace Q473Plus.Lie.Sharp
open Matrix

theorem principal_closed_fixes {p : ℕ} [Fact p.Prime] (m r h : ℕ) (v : Fin m → ℤ_[p])
    (g : principal m (p : ℤ_[p]) r)
    (hg : g ∈ (Subgroup.derivedSeries (principal m (p : ℤ_[p]) r) h).topologicalClosure)
    (j : Fin m) : (p : ℤ_[p])^(r*2^h) ∣ (g.val.val *ᵥ v - v) j := by
  let U := principal m (p : ℤ_[p]) r
  let V : U → ℤ_[p] := fun u => (u.val.val *ᵥ v - v) j
  have ct : Continuous V := by
    simp only [V,Pi.sub_apply,Matrix.mulVec,dotProduct]
    fun_prop
  let a := (p : ℤ_[p])^(r*2^h)
  have cls : IsClosed (Set.range (fun b : ℤ_[p] => a*b)) :=
    (isCompact_range (show Continuous (fun b : ℤ_[p] => a*b) by fun_prop)).isClosed
  have clo : closure (Subgroup.derivedSeries U h : Set U) ⊆
      V ⁻¹' Set.range (fun b : ℤ_[p] => a*b) := by
    apply closure_minimal _ (cls.preimage ct)
    intro z hz
    obtain ⟨b,hb⟩ := principal_fixes m (p : ℤ_[p]) r h v z hz j
    exact ⟨b,hb.symm⟩
  obtain ⟨b,hb⟩ := clo hg
  exact ⟨b,hb.symm⟩

end Q473Plus.Lie.Sharp
