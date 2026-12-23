import s08_2091_detect

namespace Q473.CleanSameHom2091
open LieAlgebra Q473.X2091

set_option maxHeartbeats 1600000

variable {K S L I : Type*} [Field K] [CharZero K]
  [LieRing S] [LieAlgebra K S] [LieRing L] [LieAlgebra K L]
  [Fintype I] [DecidableEq I]

abbrev Triple (M : Type*) := M × M × M

def cyclic (x y z : L) (r : Triple L) : L :=
  ⁅z,r.1⁆ + ⁅x,r.2.1⁆ + ⁅y,r.2.2⁆

def differential (x y z : L) (t : Triple L) : Triple L :=
  (⁅t.1,y⁆ + ⁅x,t.2.1⁆ - t.2.2,
   ⁅t.2.1,z⁆ + ⁅y,t.2.2⁆ - (t.2.1+t.2.1),
   ⁅t.2.2,x⁆ + ⁅z,t.1⁆ - (t.1+t.1))

/-- Conditional step only. The spanning input is 2032 and the cochain
splitting input is 2048. Both are used at the very same detected map. -/
theorem samehom (b : Module.Basis (Fin 3) K S) (c : Module.Basis I K L)
    (ef : ⁅b 0, b 1⁆ = b 2) (fh : ⁅b 1, b 2⁆ = b 1 + b 1)
    (he : ⁅b 2, b 0⁆ = b 0 + b 0)
    (l : L →ₗ[K] K) {N : ℕ} {v : L} (hv : Balanced N v) (hne : l v ≠ 0)
    (span2032 : (derivedSeries K L N).toSubmodule =
      ⨆ f : S →ₗ⁅K⁆ L, LinearMap.range f.toLinearMap)
    (split2048 : ∀ x y z : L, ⁅x,y⁆ = z → ⁅y,z⁆ = y+y → ⁅z,x⁆ = x+x →
      ∃ (D : Triple L →ₗ[K] Triple L) (E : Triple L →ₗ[K] L)
        (P : Triple L →ₗ[K] Triple L) (Q : L →ₗ[K] Triple L),
        (∀ t, D t = differential x y z t) ∧ (∀ r, E r = cyclic x y z r) ∧
        D.comp P + Q.comp E = LinearMap.id) :
    let a := c.prod (c.prod c)
    ∃ (u : S →ₗ⁅K⁆ L) (i : Fin 3) (w : K)
      (D : Triple L →ₗ[K] Triple L) (E : Triple L →ₗ[K] L)
      (P : Triple L →ₗ[K] Triple L) (Q : L →ₗ[K] Triple L),
      let x := u (b 0)
      let y := u (b 1)
      let z := u (b 2)
      let U := LinearMap.toMatrix b c u.toLinearMap
      ⁅x,y⁆ = z ∧ ⁅y,z⁆ = y+y ∧ ⁅z,x⁆ = x+x ∧
      l (u (b i)) ≠ 0 ∧ l (u (b i)) * w = 1 ∧
      (∑ j, U j i * l (c j)) * w = 1 ∧
      (∀ t, D t = differential x y z t) ∧ (∀ r, E r = cyclic x y z r) ∧
      D.comp P + Q.comp E = LinearMap.id ∧
      LinearMap.toMatrix a a D * LinearMap.toMatrix a a P +
        LinearMap.toMatrix c a Q * LinearMap.toMatrix a c E = 1 := by
  let a := c.prod (c.prod c)
  obtain ⟨u,i,w,hi,hw⟩ := detect b l hv hne span2032
  have h₁ : ⁅u (b 0),u (b 1)⁆ = u (b 2) := by rw [← u.map_lie, ef]
  have h₂ : ⁅u (b 1),u (b 2)⁆ = u (b 1) + u (b 1) := by
    rw [← u.map_lie, fh, map_add]
  have h₃ : ⁅u (b 2),u (b 0)⁆ = u (b 0) + u (b 0) := by
    rw [← u.map_lie, he, map_add]
  obtain ⟨D,E,P,Q,hD,hE,hPQ⟩ := split2048 _ _ _ h₁ h₂ h₃
  refine ⟨u,i,w,D,E,P,Q,h₁,h₂,h₃,hi,hw,?_,hD,hE,hPQ,?_⟩
  · have col := congrArg l (c.sum_repr (u (b i)))
    rw [map_sum] at col
    simp only [map_smul, smul_eq_mul] at col
    simp only [LinearMap.toMatrix_apply]
    exact (congrArg (fun t : K => t * w) col).trans hw
  · have hm := congrArg (LinearMap.toMatrix a a) hPQ
    rw [map_add, LinearMap.toMatrix_comp a a a, LinearMap.toMatrix_comp a c a,
      LinearMap.toMatrix_id] at hm
    exact hm

end Q473.CleanSameHom2091

#print axioms Q473.CleanSameHom2091.samehom
