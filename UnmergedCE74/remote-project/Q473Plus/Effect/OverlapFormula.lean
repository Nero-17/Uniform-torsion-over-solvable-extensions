import Q473Plus.Effect.AssembleSystem
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {J : Type} {n : ℕ} {S : Type} [Field S]
  (M : X.Modules) (U : J → X.Opens) (u : ∀ j, Γ(M,U j))
  (r : ∀ j, Fin n → Γ(X,U j))

theorem overlap_formula (ev : ∀ i j, Γ(X,U i ⊓ U j) →+* S)
    (inj : ∀ i j, Function.Injective (ev i j))
    (factor : J → S) (value : Fin n → S)
    (transition : ∀ i j, Γ(X,U i ⊓ U j))
    (ratio : ∀ i j, ev i j (transition i j) * factor i = factor j)
    (frame : ∀ i j, M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (u i) =
      transition i j • M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (u j))
    (left : ∀ i j k, ev i j (X.presheaf.map
      (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (r i k)) = value k * factor i)
    (right : ∀ i j k, ev i j (X.presheaf.map
      (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (r j k)) = value k * factor j)
    (k : Fin n) (i j : J) :
      M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (r i k • u i) =
      M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (r j k • u j) := by
  rw [Scheme.Modules.map_smul,Scheme.Modules.map_smul,frame,smul_smul]
  congr 1
  apply inj i j
  rw [map_mul,left,right,mul_assoc,mul_comm (factor i),ratio]
end
end Q473Plus.Effect.Payload
