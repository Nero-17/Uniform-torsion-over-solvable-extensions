import CadOrbitCover25

namespace Q473Plus.Cad
open MvPolynomial

-- CE74 2989: a single finite cover works for every extension and evaluation.
theorem regularFree_cover_point25 (G K : Type) [Group G] [_root_.Finite G]
    [Field K] [Infinite K] :
    ∃ S : Finset (MvPolynomial G K),
      ∀ {L A : Type} [Field L] [Algebra K L] [CommRing A] [Algebra K A]
        (v : G → L), regularFree25 v →
        ∀ (φ : MvPolynomial G K →ₐ[K] A) (ev : A →ₐ[K] L)
          (act : G → A ≃ₐ[K] A),
          (∀ j : G, ev (φ (X j)) = v j) →
          (∀ g j : G, act g (φ (X j)) = φ (X (g * j))) →
          ∃ P ∈ S,
            (PrimeSpectrum.basicOpen P : Set (PrimeSpectrum (MvPolynomial G K))) ⊆
              regularFreeSpec25 G K ∧
            (∀ g : G, act g (φ P) = φ P) ∧ ev (φ P) ≠ 0 := by
  obtain ⟨S, hi, cover⟩ := regularFree_orbit_cover25 G K
  refine ⟨S, ?_⟩
  intro L A _ _ _ _ v hv φ ev act he ha
  obtain ⟨P, hp, hx⟩ := (cover (evalPoint25 K v)).mp
    ((regularFree_iff_spec25 (K := K) v).mp hv)
  refine ⟨P, hp, fun x h => (cover x).mpr ⟨P, hp, h⟩, ?_, ?_⟩
  · intro g
    have h : (act g).toAlgHom.comp φ = φ.comp (rename (fun j : G => g * j)) := by
      ext j
      simp [ha]
    exact (DFunLike.congr_fun h P).trans (congrArg φ (hi P hp g))
  · have h : ev.comp φ = aeval v := by
      ext j
      simp [he]
    change ev.comp φ P ≠ 0
    rw [h]
    exact hx

end Q473Plus.Cad
