import Q473Plus.Effect.ConeTransform
import Q473Plus.Effect.TranslationTest
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {r p l : ℕ}

theorem cone_transform_points (c : R → k) (one : R)
    (a : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (x y : Fin p → Ω) (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (eq : coneIdeal c a y = Ideal.map (framePull 1 f).toRingHom (coneIdeal c a x))
    (u : Fin r → Ω) :
    holds c (coneQuery one a) (Sum.elim y (fun j => f u j.2)) ↔
    holds c (coneQuery one a) (Sum.elim x (fun j => u j.2)) := by
  have h : Function.uncurry (inFrame (t := 1) f (fun j => f u j.2)) =
      (fun j => u j.2) := by
    funext j
    change f.symm (f u) j.2 = u j.2
    rw [f.symm_apply_apply]
  rw [cone_transform c one a x y f eq, h]

theorem cone_transform_graphs (c : R → k) (one : R)
    (b : Fin l → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (x y : Fin p → Ω) (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (eq : coneIdeal c b y = Ideal.map (framePull 3 f).toRingHom (coneIdeal c b x))
    (u v w : Fin r → Ω) :
    holds c (coneQuery one b) (Sum.elim y (triple (f u) (f v) (f w))) ↔
    holds c (coneQuery one b) (Sum.elim x (triple u v w)) := by
  have h : Function.uncurry (inFrame f (triple (f u) (f v) (f w))) = triple u v w := by
    funext j
    obtain ⟨i,j⟩ := j
    fin_cases i
    · change f.symm (f u) j = u j
      rw [f.symm_apply_apply]
    · change f.symm (f v) j = v j
      rw [f.symm_apply_apply]
    · change f.symm (f w) j = w j
      rw [f.symm_apply_apply]
  rw [cone_transform c one b x y f eq, h]

end Q473Plus.Effect.Atlas.Query

