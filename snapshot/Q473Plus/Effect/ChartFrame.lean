import Q473Plus.Effect.AffineValue
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {K R L : Type} [Field K] [CommRing R] [Field L]
  [Algebra K R] [Algebra K L] (j : Spec (CommRingCat.of R) ⟶ X)
  (M : X.Modules) {n : ℕ} (s : Fin n → Γ(M,⊤))

structure ChartFrame (z : Fin n → R) where
  U : X.Opens
  hj : ⊤ ≤ j ⁻¹ᵁ U
  u : Γ(M,U)
  r : Fin n → Γ(X,U)
  localEq : ∀ i, M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (s i) = r i • u
  coordinates : ∀ i, chartScalar j hj (r i) = z i

theorem chart_frame_values (z : Fin n → R) (a : ChartFrame j M s z) (v : R →ₐ[K] L)
    (basis : Module.Basis Unit L (atPoint M (chartPoint j v)))
    (hb : basis () = fibreValue M (chartPoint j v) a.u (in_chart j v a.hj)) :
    List.ofFn (fun i => v (z i)) ∈
      fibreLists (L := L) (sheafFibre M (chartPoint j v) s).s := by
  have eq := frame_coordinates M (chartPoint j v) s a.r a.u (in_chart j v a.hj)
    a.localEq basis hb
  have e (i) : scalarValue (chartPoint j v) (a.r i) (in_chart j v a.hj) = v (z i) :=
    (affine_value j v a.hj (a.r i)).trans (congrArg v (a.coordinates i))
  rw [← funext e]
  exact eq
end
end Q473Plus.Effect.Payload
