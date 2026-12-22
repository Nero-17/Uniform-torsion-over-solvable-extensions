import Q473Plus.Effect.TensorPresentation
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {J S : Type} [Field S]
  (U : J → X.Opens) (p : X) (hp : ∀ i, p ∈ U i)
  (e : X.presheaf.stalk p ≃+* S) (z : J → S)

theorem ratio_sections {I : Type} (r : ∀ i, I → Γ(X,U i)) (v : I → S)
    (coord : ∀ i k, e (X.presheaf.germ _ p (hp i) (r i k)) = v k * z i)
    (units : ∀ i, ∃ k, IsUnit (r i k)) (i j : J) :
    ∃ a : Γ(X,U i ⊓ U j), e (X.presheaf.germ (U i ⊓ U j) p ⟨hp i,hp j⟩ a) * z i = z j := by
  obtain ⟨k,b,hb⟩ := units i
  let l := homOfLE (inf_le_left : U i ⊓ U j ≤ U i)
  let m := homOfLE (inf_le_right : U i ⊓ U j ≤ U j)
  have h : p ∈ U i ⊓ U j := ⟨hp i,hp j⟩
  let w := e.toRingHom.comp (X.presheaf.germ _ p h).hom
  have aux (a : J) (g : U i ⊓ U j ⟶ U a) (s : Γ(X,U a)) :
      w (X.presheaf.map g.op s) = e (X.presheaf.germ _ p (hp a) s) := by
    exact congrArg e (ConcreteCategory.congr_hom (X.presheaf.germ_res g p h) s)
  refine ⟨X.presheaf.map m.op (r j k) * X.presheaf.map l.op (↑(b⁻¹) : Γ(X,U i)), ?_⟩
  change w _ * z i = z j
  have inv : w (X.presheaf.map l.op (↑(b⁻¹) : Γ(X,U i))) * (v k * z i) = 1 := by
    rw [← coord i k,← aux i l,← map_mul,← map_mul,← hb,Units.inv_mul,map_one,map_one]
  rw [map_mul,aux j m,coord]
  linear_combination z j * inv
end
end Q473Plus.Effect.Payload
