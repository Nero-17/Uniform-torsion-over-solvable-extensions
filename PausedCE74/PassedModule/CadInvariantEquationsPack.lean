import CadInvariantFramePack
import CadFreeOpen25

namespace Q473Plus.Cad
open MvPolynomial

theorem invariant_equations_point2970
    {K L V W ι : Type} [Field K] [Field L] [Algebra K L] [Infinite K]
    [FiniteDimensional K L] [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 3) V] [Module (ZMod 3) W]
    (e : V ≃ₗ[ZMod 3] W)
    (ρ : (L ≃ₐ[K] L) →* (W ≃ₗ[ZMod 3] W)) (faithful : Function.Injective ρ)
    [IsGalois K L] (S : Set (MvPolynomial ι K))
    (act : (V ≃ₗ[ZMod 3] V) →
      (MvPolynomial ι K ⧸ Ideal.span S) ≃ₐ[K] (MvPolynomial ι K ⧸ Ideal.span S))
    (coord : (V ≃ₗ[ZMod 3] W) → {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v} → ι → L)
    (equations : ∀ x v, ∀ f ∈ S, aeval (coord x v) f = 0)
    (shift : (V ≃ₗ[ZMod 3] V) → ι → ι)
    (pull : ∀ h i, act h (Ideal.Quotient.mk (Ideal.span S) (X i)) =
      Ideal.Quotient.mk (Ideal.span S) (X (shift h i)))
    (move : ∀ (x : V ≃ₗ[ZMod 3] W) (v w : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v})
      (h : V ≃ₗ[ZMod 3] V), (∀ j, w.val j = v.val (h * j)) → ∀ i,
      coord (h.trans x) w i = coord x v (shift h i))
    (gal : ∀ (σ : L ≃ₐ[K] L) (x : V ≃ₗ[ZMod 3] W)
      (v w : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v}),
      (∀ j, w.val j = σ (v.val j)) → ∀ i, σ (coord x v i) = coord (x.trans (ρ σ)) w i) :
    ∃ v : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v},
      evalPoint25 K v.val ∈ regularFreeSpec25 (V ≃ₗ[ZMod 3] V) K ∧
      (∀ σ, ∃! h : V ≃ₗ[ZMod 3] V, e.trans (ρ σ) = h.trans e ∧
        ∀ j, σ (v.val j) = v.val (h * j)) ∧
      ∃! y : quotientInvariants25 (Ideal.span S) act →ₐ[K] K,
        ∀ (a : quotientInvariants25 (Ideal.span S) act) (f : MvPolynomial ι K),
          Ideal.Quotient.mk (Ideal.span S) f = a.val →
          algebraMap K L (y a) = aeval (coord e v) f := by
  let ev := fun x v => (aeval (coord x v) : MvPolynomial ι K →ₐ[K] L)
  have vanish : ∀ x v, ∀ f ∈ Ideal.span S, ev x v f = 0 := by
    intro x v
    have le : Ideal.span S ≤ RingHom.ker (ev x v).toRingHom :=
      Ideal.span_le.mpr (fun f hf => equations x v f hf)
    exact fun f hf => le hf
  have tr : ∀ (x : V ≃ₗ[ZMod 3] W) (v w : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v})
      (h : V ≃ₗ[ZMod 3] V), (∀ j, w.val j = v.val (h * j)) → ∀ f : MvPolynomial ι K,
      ev (h.trans x) w f = Ideal.Quotient.liftₐ (Ideal.span S) (ev x v) (vanish x v)
        (act h (Ideal.Quotient.mk (Ideal.span S) f)) := by
    intro x v w h hw
    let q := Ideal.Quotient.liftₐ (Ideal.span S) (ev x v) (vanish x v)
    have eq : ev (h.trans x) w =
        q.comp ((act h).toAlgHom.comp (Ideal.Quotient.mkₐ K (Ideal.span S))) := by
      apply MvPolynomial.algHom_ext
      intro i
      change aeval (coord (h.trans x) w) (X i : MvPolynomial ι K) =
        q (act h (Ideal.Quotient.mk (Ideal.span S) (X i)))
      rw [pull]
      change aeval (coord (h.trans x) w) (X i : MvPolynomial ι K) =
        aeval (coord x v) (X (shift h i) : MvPolynomial ι K)
      rw [aeval_X, aeval_X, move x v w h hw]
    exact fun f => DFunLike.congr_fun eq f
  obtain ⟨v, diag, y, hy, uniq⟩ := invariant_frame_point2970 e ρ faithful
    (Ideal.span S) act ev vanish tr (by
      intro σ x v w hw
      have eq : σ.toAlgHom.comp (ev x v) = ev (x.trans (ρ σ)) w := by
        apply MvPolynomial.algHom_ext
        intro i
        change σ (aeval (coord x v) (X i : MvPolynomial ι K)) =
          aeval (coord (x.trans (ρ σ)) w) (X i : MvPolynomial ι K)
        rw [aeval_X, aeval_X, gal σ x v w hw]
      exact fun f => DFunLike.congr_fun eq f)
  refine ⟨v, ?_, diag, y, ?_, ?_⟩
  · apply (evalPoint_mem_regularFreeSpec25 _).mpr
    intro g hg
    by_contra hn
    apply hg
    apply v.property g
    intro j
    by_contra hj
    exact hn ⟨j, hj⟩
  · intro a f hf
    have ha := hy a
    change algebraMap K L (y a) =
      Ideal.Quotient.liftₐ (Ideal.span S) (ev e v) (vanish e v) a.val at ha
    rw [← hf] at ha
    exact ha
  · intro z hz
    apply uniq
    intro a
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective a.val
    change algebraMap K L (z a) =
      Ideal.Quotient.liftₐ (Ideal.span S) (ev e v) (vanish e v) a.val
    rw [← hf]
    exact hz a f hf

end Q473Plus.Cad
