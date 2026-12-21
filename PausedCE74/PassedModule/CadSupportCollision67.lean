import CadSupportBaseChange

namespace Q473Plus.Cad
open MvPolynomial

theorem support_collision67 (G K : Type) [Group G] [_root_.Finite G] [Field K] [Infinite K] :
    ∃ S : Finset (MvPolynomial G K),
    ∃ branch : ∀ (L : Type) [Field L] [Algebra K L], {v : G → L // regularFree25 v} → ↥S,
    (∀ (L : Type) [Field L] [Algebra K L] (v : {v : G → L // regularFree25 v}),
      aeval v.val (branch L v).val ≠ 0 ∧
      (PrimeSpectrum.basicOpen (branch L v).val : Set (PrimeSpectrum (MvPolynomial G K))) ⊆
        regularFreeSpec25 G K) ∧
    ∀ (L M Ω : Type) [Field L] [Field M] [Field Ω] [Algebra K L] [Algebra K M] [Algebra K Ω]
      (σ : L →ₐ[K] Ω) (τ : M →ₐ[K] Ω)
      (v : {v : G → L // regularFree25 v}) (w : {v : G → M // regularFree25 v})
      (h : G), (∀ j, τ (w.val j) = σ (v.val (h * j))) →
      ∀ (a b : K), ((branch L v, a) = (branch M w, b) ↔
        σ (algebraMap K L a) = τ (algebraMap K M b)) := by
  classical
  obtain ⟨S,pick,hit,sub,nonempty,transport⟩ := stable_support_selector53 G K
  let branch : ∀ (L : Type) [Field L] [Algebra K L], {v : G → L // regularFree25 v} → ↥S :=
    fun L _ _ v => pick ⟨_,nonempty L v.val v.property⟩
  refine ⟨S,branch,?_,?_⟩
  · intro L fld alg v
    exact ⟨hit ⟨_,nonempty L v.val v.property⟩, sub _⟩
  intro L M Ω fl fm fo al am ao σ τ v w h move a b
  obtain ⟨hw,eq,_⟩ := same_branch_conjugates54 S pick hit w.val
    (nonempty M w.val w.property) τ
  have same : branch L v = branch M w :=
    (transport L Ω σ v.val (fun j => τ (w.val j)) h move
      (nonempty L v.val v.property) hw).symm.trans eq
  rw [same, σ.commutes, τ.commutes]
  constructor
  · intro he
    exact congrArg (algebraMap K Ω) (congrArg Prod.snd he)
  · intro he
    rw [(algebraMap K Ω).injective he]

end Q473Plus.Cad
