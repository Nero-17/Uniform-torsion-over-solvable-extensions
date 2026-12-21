import CadOrbitCover25

namespace Q473Plus.Cad
open MvPolynomial

theorem stable_support_selector53
    (G K : Type) [Group G] [_root_.Finite G] [Field K] [Infinite K] :
    ∃ S : Finset (MvPolynomial G K),
      ∃ pick : {T : Set ↥S // T.Nonempty} → ↥S,
      (∀ T, pick T ∈ T.val) ∧
      (∀ p : ↥S, (PrimeSpectrum.basicOpen p.val :
        Set (PrimeSpectrum (MvPolynomial G K))) ⊆ regularFreeSpec25 G K) ∧
      (∀ (L : Type) [Field L] [Algebra K L] (v : G → L),
        regularFree25 v →
        {p : ↥S | aeval v p.val ≠ 0}.Nonempty) ∧
      ∀ (L M : Type) [Field L] [Field M] [Algebra K L] [Algebra K M]
        (φ : L →ₐ[K] M) (v : G → L) (w : G → M) (h : G),
        (∀ j, w j = φ (v (h * j))) →
        ∀ (hv : {p : ↥S | aeval v p.val ≠ 0}.Nonempty)
          (hw : {p : ↥S | aeval w p.val ≠ 0}.Nonempty),
        pick ⟨_, hw⟩ = pick ⟨_, hv⟩ := by
  classical
  obtain ⟨S, inv, cover⟩ := regularFree_orbit_cover25 G K
  let pick : {T : Set ↥S // T.Nonempty} → ↥S :=
    fun T => Classical.choose T.property
  refine ⟨S, pick, fun T => Classical.choose_spec T.property, ?_, ?_, ?_⟩
  · intro p x hx
    exact (cover x).mpr ⟨p.val, p.property, hx⟩
  · intro L fld alg v hv
    obtain ⟨P, hP, hp⟩ := (cover (evalPoint25 K v)).mp
      ((regularFree_iff_spec25 (K := K) v).mp hv)
    exact ⟨⟨P, hP⟩, hp⟩
  intro L M fldL fldM algL algM φ v w h move hv hw
  apply congrArg pick
  apply Subtype.ext
  apply Set.ext
  intro p
  have he : (φ.comp (aeval v : MvPolynomial G K →ₐ[K] L)).comp
      (rename (fun j : G => h * j)) =
      (aeval w : MvPolynomial G K →ₐ[K] M) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [move]
  change (aeval w : MvPolynomial G K →ₐ[K] M) p.val ≠ 0 ↔
    (aeval v : MvPolynomial G K →ₐ[K] L) p.val ≠ 0
  rw [← he, AlgHom.comp_apply, inv p.val p.property h,
    AlgHom.comp_apply]
  constructor
  · intro hn h
    exact hn (by rw [h, map_zero])
  · intro hn h
    exact hn (φ.injective (h.trans (map_zero φ).symm))

end Q473Plus.Cad
