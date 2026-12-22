import Q473Plus.Effect.TripleTransform
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {r p l : ℕ}

theorem graph_scale_blocks (c : R → k) (one : R)
    (b : Fin l → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (x y : Fin p → Ω) (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (hb : coneIdeal c b y = Ideal.map (framePull 3 f).toRingHom (coneIdeal c b x))
    (scale : ∀ (u : Fin 3 → Fin r → Ω) (t : Fin 3 → Ω), (∀ i, t i ≠ 0) →
      (holds c (coneQuery one b) (Sum.elim x (Function.uncurry (fun i => t i • u i))) ↔
       holds c (coneQuery one b) (Sum.elim x (Function.uncurry u)))) :
    (∀ (u v w : Fin r → Ω) (t : Ω), t ≠ 0 →
      (holds c (coneQuery one b) (Sum.elim x (triple u (t • v) w)) ↔
       holds c (coneQuery one b) (Sum.elim x (triple u v w)))) ∧
    (∀ (u v w : Fin r → Ω) (t : Ω), t ≠ 0 →
      (holds c (coneQuery one b) (Sum.elim y (triple u v (t • w))) ↔
       holds c (coneQuery one b) (Sum.elim y (triple u v w)))) := by
  have aux (u v w : Fin r → Ω) (a d e : Ω) (ha : a ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) :
      holds c (coneQuery one b) (Sum.elim x (triple (a • u) (d • v) (e • w))) ↔
      holds c (coneQuery one b) (Sum.elim x (triple u v w)) := by
    have eq : Function.uncurry (fun i => ![a,d,e] i • ![u,v,w] i) =
        triple (a • u) (d • v) (e • w) := by
      funext q
      obtain ⟨i,j⟩ := q
      fin_cases i <;> rfl
    have eq' : Function.uncurry ![u,v,w] = triple u v w := by
      funext q
      obtain ⟨i,j⟩ := q
      fin_cases i <;> rfl
    rw [← eq, ← eq']
    apply scale
    intro i
    fin_cases i
    · exact ha
    · exact hd
    · exact he
  constructor
  · intro u v w t ht
    simpa only [one_smul] using aux u v w 1 t 1 one_ne_zero ht one_ne_zero
  · intro u v w t ht
    obtain ⟨u,rfl⟩ := f.surjective u
    obtain ⟨v,rfl⟩ := f.surjective v
    obtain ⟨w,rfl⟩ := f.surjective w
    rw [← map_smul f t w, cone_transform_graphs c one b x y f hb, cone_transform_graphs c one b x y f hb]
    simpa only [one_smul] using aux u v w 1 1 t one_ne_zero one_ne_zero ht
end Q473Plus.Effect.Atlas.Query


