import CadSameBranch48

namespace Q473Plus.Cad
open MvPolynomial

theorem stable_frame_selector52 (G K : Type) [Group G] [_root_.Finite G]
    [Field K] [Infinite K] :
    ∃ S : Finset (MvPolynomial G K),
      ∀ (L : Type) [Field L] [Algebra K L],
      ∃ selectBranch : {v : G → L // regularFree25 v} → ↥S,
        (∀ v, evalPoint25 K v.val ∈ PrimeSpectrum.basicOpen (selectBranch v).val ∧
          (PrimeSpectrum.basicOpen (selectBranch v).val :
            Set (PrimeSpectrum (MvPolynomial G K))) ⊆ regularFreeSpec25 G K) ∧
        ∀ v w : {v : G → L // regularFree25 v}, ∀ h : G,
          (∀ j, w.val j = v.val (h * j)) → selectBranch w = selectBranch v := by
  classical
  obtain ⟨S,inv,cover⟩ := regularFree_same_branch48 G K
  refine ⟨S, ?_⟩
  intro L fld alg
  let values := fun v : {v : G → L // regularFree25 v} =>
    fun p : ↥S => (aeval v.val : MvPolynomial G K →ₐ[K] L) p.val
  have hit : ∀ f : Set.range values, ∃ p : ↥S, f.val p ≠ 0 ∧
      (PrimeSpectrum.basicOpen p.val : Set (PrimeSpectrum (MvPolynomial G K))) ⊆
        regularFreeSpec25 G K := by
    rintro ⟨_,v,rfl⟩
    obtain ⟨P,hP,sub,hn,_⟩ := cover L v.val v.property
    exact ⟨⟨P,hP⟩,hn,sub⟩
  choose pick hp using hit
  let key := fun v => (⟨values v,v,rfl⟩ : Set.range values)
  refine ⟨fun v => pick (key v), fun v => ⟨(hp (key v)).1,(hp (key v)).2⟩, ?_⟩
  intro v w h hw
  apply congrArg pick
  apply Subtype.ext
  change values w = values v
  funext p
  have he : (aeval v.val : MvPolynomial G K →ₐ[K] L).comp
      (rename (fun j : G => h * j)) = aeval w.val := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [hw]
  change (aeval w.val : MvPolynomial G K →ₐ[K] L) p.val = _
  rw [← he, AlgHom.comp_apply, inv p.val p.property h] <;> rfl

end Q473Plus.Cad

