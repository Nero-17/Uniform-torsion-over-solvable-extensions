import CadGaloisFrameOpen25

namespace Q473Plus.Cad
open MvPolynomial

theorem regularFree_local_eval25 {G K L : Type} [Group G] [_root_.Finite G]
    [Field K] [Field L] [Algebra K L] (v : G → L) (hv : regularFree25 v) :
    ∃ d : MvPolynomial G K,
      evalPoint25 K v ∈ PrimeSpectrum.basicOpen d ∧
      (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum (MvPolynomial G K))) ⊆
        regularFreeSpec25 G K ∧
      ∃ f : Localization.Away d →+* L, ∀ a : MvPolynomial G K,
        f (algebraMap _ (Localization.Away d) a) = aeval v a := by
  classical
  have hm := (regularFree_iff_spec25 (K := K) v).mp hv
  obtain ⟨U,hU,hx,hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    hm isOpen_regularFreeSpec25
  obtain ⟨d,rfl⟩ := hU
  refine ⟨d,hx,hsub,?_⟩
  let ev := (aeval v : MvPolynomial G K →ₐ[K] L).toRingHom
  have hd : ev d ≠ 0 := hx
  have units : ∀ z : Submonoid.powers d, IsUnit (ev z.val) := by
    intro z
    obtain ⟨n,hn⟩ := z.property
    rw [← hn, map_pow]
    exact (isUnit_iff_ne_zero.mpr hd).pow n
  refine ⟨IsLocalization.lift (S := Localization.Away d) units, ?_⟩
  intro a
  exact IsLocalization.lift_eq units a

end Q473Plus.Cad
