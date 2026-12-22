import Q473Plus.Effect.MonomialCount
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (P : Ranked K → Prop)

theorem singleton_charts (a : Subtype P)
    (sub : ∀ b, a.val.family.valid b → Subsingleton (a.val.family.points b))
    (b) (hb : a.val.family.valid b) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R)
        (S : Finset R), Submodule.span K (S : Set R) = ⊤ ∧ S.card ≤ 1 ∧
          Nonempty (a.val.family.points b ↪ (R →ₐ[K] K)) := by
  classical
  let := sub b hb
  refine ⟨K,inferInstance,inferInstance,{1},?_,by simp,
    ⟨⟨fun _ => AlgHom.id K K,fun _ _ _ => Subsingleton.elim _ _⟩⟩⟩
  rw [Finset.coe_singleton]
  apply top_unique
  intro x _
  exact Submodule.mem_span_singleton.mpr ⟨x,by simp⟩

theorem singleton_terminal_pass (a : Subtype P) (hr : 0 < a.val.r) (hd : 0 < a.val.d) :
    terminalBound P (fun _ => some 1) a 1 = true :=
  (terminalBound_spec P _ a 1 hr hd).mpr rfl
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

