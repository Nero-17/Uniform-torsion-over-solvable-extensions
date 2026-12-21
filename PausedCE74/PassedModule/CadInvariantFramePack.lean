import CadGaloisFramePoint
import CadQuotEval25

namespace Q473Plus.Cad

theorem invariant_frame_point2970
    {K L V W P : Type} [Field K] [Field L] [Algebra K L] [Infinite K]
    [FiniteDimensional K L] [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 3) V] [Module (ZMod 3) W] [CommRing P] [Algebra K P]
    (e : V ≃ₗ[ZMod 3] W)
    (ρ : (L ≃ₐ[K] L) →* (W ≃ₗ[ZMod 3] W)) (faithful : Function.Injective ρ)
    [IsGalois K L] (I : Ideal P)
    (act : (V ≃ₗ[ZMod 3] V) → (P ⧸ I) ≃ₐ[K] (P ⧸ I))
    (eval : (V ≃ₗ[ZMod 3] W) → {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v} → P →ₐ[K] L)
    (vanish : ∀ x v, ∀ z ∈ I, eval x v z = 0)
    (translate : ∀ (x : V ≃ₗ[ZMod 3] W) (v w : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v})
      (h : V ≃ₗ[ZMod 3] V), (∀ j, w.val j = v.val (h * j)) → ∀ z : P,
      eval (h.trans x) w z =
        Ideal.Quotient.liftₐ I (eval x v) (vanish x v) (act h (Ideal.Quotient.mk I z)))
    (conjugate : ∀ (σ : L ≃ₐ[K] L) (x : V ≃ₗ[ZMod 3] W)
      (v w : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v}),
      (∀ j, w.val j = σ (v.val j)) → ∀ z : P, σ (eval x v z) = eval (x.trans (ρ σ)) w z) :
    ∃ v : {v : (V ≃ₗ[ZMod 3] V) → L // regularFree25 v},
      (∀ σ, ∃! h : V ≃ₗ[ZMod 3] V, e.trans (ρ σ) = h.trans e ∧
        ∀ j, σ (v.val j) = v.val (h * j)) ∧
      ∃! y : quotientInvariants25 I act →ₐ[K] K, ∀ a,
        algebraMap K L (y a) = quotientInvariantEval25 I act (eval e v) (vanish e v) a := by
  refine galois_frame_point2970 e ρ faithful
    (fun x v => quotientInvariantEval25 I act (eval x v) (vanish x v)) ?_ ?_
  · intro x v w h hw
    apply AlgHom.ext
    intro a
    have fixed : ∀ g, act g a.val = a.val := a.property
    have move : ∀ b : P ⧸ I,
        Ideal.Quotient.liftₐ I (eval (h.trans x) w) (vanish (h.trans x) w) b =
        Ideal.Quotient.liftₐ I (eval x v) (vanish x v) (act h b) := by
      intro b
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact translate x v w h hw z
    exact (move a.val).trans (congrArg (Ideal.Quotient.liftₐ I (eval x v) (vanish x v)) (fixed h))
  · intro σ x v w hw a
    have move : ∀ b : P ⧸ I,
        σ (Ideal.Quotient.liftₐ I (eval x v) (vanish x v) b) =
        Ideal.Quotient.liftₐ I (eval (x.trans (ρ σ)) w) (vanish (x.trans (ρ σ)) w) b := by
      intro b
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact conjugate σ x v w hw z
    exact move a.val

end Q473Plus.Cad
