import Q473Plus.Effect.SheafValue
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {L : Type} [Field L] (M : X.Modules)
  (x : Spec (CommRingCat.of L) ⟶ X) {n : ℕ}

def sheafFibre (s : Fin n → Γ(M,⊤)) : Fibre L where
  V := atPoint M x
  n := n
  s i := fibreValue M x (s i) le_rfl

theorem frame_coordinates {U : X.Opens} (s : Fin n → Γ(M,⊤))
    (r : Fin n → Γ(X,U)) (u : Γ(M,U)) (h : ⊤ ≤ x ⁻¹ᵁ U)
    (localEq : ∀ i, M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (s i) = r i • u)
    (basis : Module.Basis Unit L (atPoint M x)) (hb : basis () = fibreValue M x u h) :
    List.ofFn (fun i => scalarValue x (r i) h) ∈
      fibreLists (L := L) (sheafFibre M x s).s := by
  let e := basis.equivFun.trans (LinearEquiv.funUnique Unit L L)
  refine ⟨e,?_⟩
  change List.ofFn _ = List.ofFn (fun i => e (fibreValue M x (s i) le_rfl))
  apply congrArg List.ofFn
  funext i
  rw [fibre_res M x (s i) h,localEq,fibre_smul,← hb,map_smul]
  change _ = _ • basis.equivFun (basis ()) ()
  simp
end
end Q473Plus.Effect.Payload
