import CadOrbitCover25

namespace Q473Plus.Cad
open MvPolynomial

theorem regularFree_same_branch48 (G K : Type) [Group G] [_root_.Finite G]
    [Field K] [Infinite K] :
    ∃ S : Finset (MvPolynomial G K),
      (∀ P ∈ S, ∀ a : G, rename (fun j : G => a * j) P = P) ∧
      ∀ (L : Type) [Field L] [Algebra K L] (v : G → L), regularFree25 v →
        ∃ P ∈ S, (PrimeSpectrum.basicOpen P : Set (PrimeSpectrum (MvPolynomial G K))) ⊆
          regularFreeSpec25 G K ∧ aeval v P ≠ 0 ∧
          ∀ a : G, evalPoint25 K (fun j => v (a * j)) ∈ PrimeSpectrum.basicOpen P := by
  obtain ⟨S,inv,cover⟩ := regularFree_orbit_cover25 G K
  refine ⟨S,inv,?_⟩
  intro L fld alg v hv
  obtain ⟨P,hP,hx⟩ := (cover (evalPoint25 K v)).mp
    ((regularFree_iff_spec25 (K := K) v).mp hv)
  have hn : aeval v P ≠ 0 := hx
  refine ⟨P,hP,fun x h => (cover x).mpr ⟨P,hP,h⟩,hn,?_⟩
  intro a
  have he : (aeval v : MvPolynomial G K →ₐ[K] L).comp
      (rename (fun j : G => a * j)) = aeval (fun j => v (a * j)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  change aeval (fun j => v (a * j)) P ≠ 0
  rw [← he, AlgHom.comp_apply, inv P hP a]
  exact hn

end Q473Plus.Cad
