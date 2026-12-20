import SearchLift21Geometric
namespace Q473Plus.Effect.FiniteProof.Lift19
open Atlas Atlas.Query Extend19 Payload Leaf19
section
private def recursionReindexB {B C X Y : Type} {n r : ℕ}
    (e : B ⊕ X ≃ Fin r) (base : C ≃ B ⊕ Fin n) (point : Y ≃ X) :
    C ⊕ Y ≃ Fin n ⊕ Fin r where
  toFun := targetIndex e base point
  invFun := Sum.elim (fun i => Sum.inl (base.symm (.inr i)))
    (fun j => Sum.elim (fun b => Sum.inl (base.symm (.inl b)))
      (fun x => Sum.inr (point.symm x)) (e.symm j))
  left_inv := by
    rintro (c | y)
    · obtain ⟨b | i, rfl⟩ := base.symm.surjective c <;> simp [targetIndex]
    · simp [targetIndex]
  right_inv := by
    rintro (i | j)
    · simp [targetIndex]
    · obtain ⟨b | x, rfl⟩ := e.surjective j <;> simp [targetIndex]

variable {s p n : ℕ} {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

noncomputable def recursionDestinationB (j : (Fin (s+n) ⊕ Fin p) ≃ (Fin n ⊕ Fin (s+p)))
    (g : Polys21 K n (s+p)) : Polys21 K (s+n) p :=
  (g.1.map (MvPolynomial.rename j.symm), g.2.map (MvPolynomial.rename j.symm))

theorem recursionDestinationB_spec (j : (Fin (s+n) ⊕ Fin p) ≃ (Fin n ⊕ Fin (s+p)))
    (g : Polys21 K n (s+p)) (v : Fin n ⊕ Fin (s+p) → Ω) :
    Raw21 (recursionDestinationB j g).1 (recursionDestinationB j g).2 (v ∘ j) ↔ Raw21 g.1 g.2 v := by
  have h : (v ∘ j) ∘ j.symm = v := by
    funext i
    simp
  simp [recursionDestinationB, Raw21, MvPolynomial.aeval_rename, h]

end
set_option synthInstance.maxSize 5000
variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ t, Field (F t)] [∀ t, NumberField (F t)]
    [∀ t, Encodable (F t)] [∀ t, DecidableEq (F t)]
    (cs : ∀ t, ℕ → F t) (f : ∀ t, F t →+* F (t+1)) (N : ℕ → ℕ)
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (z : ∀ t, F t) (P : ℕ → Coeff) (rep : ∀ t, Payload.Represents (P t) (z t))

set_option maxHeartbeats 1000000 in
theorem recursionHitB (hc : ∀ t, Function.Surjective (cs t))
    (x : WidthKey I D) (a : wideTables J x) (m d : ℕ)
    (l : Polys21 (F a.1) (m+1) (bSize x))
    (g : Polys21 (F a.1) (m+1) (bSize x + pSize J e x))
    (degree : ∀ u : Fin (bSize x) → AlgebraicClosure (F a.1),
      Finite {y : Fin (m+1) → AlgebraicClosure (F a.1) // Raw21 l.1 l.2 (Sum.elim y u)} ∧
      Nat.card {y : Fin (m+1) → AlgebraicClosure (F a.1) // Raw21 l.1 l.2 (Sum.elim y u)} ≤ d)
    (graph : ∀ v : Fin (bSize x + pSize J e x) → AlgebraicClosure (F a.1),
      Raw21 (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
        (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) (v ∘ fullEquiv J e x) →
      ∃! y : Fin (m+1) → AlgebraicClosure (F a.1), Raw21 g.1 g.2 (Sum.elim y v))
    (image : ∀ (v : Fin (bSize x + pSize J e x) → AlgebraicClosure (F a.1))
      (y : Fin (m+1) → AlgebraicClosure (F a.1)), Raw21 g.1 g.2 (Sum.elim y v) →
      Raw21 (a.2.1.map (decodeEquation (layerCoeff F cs f N a.1)))
        (a.2.2.map (decodeEquation (layerCoeff F cs f N a.1))) (v ∘ fullEquiv J e x) ∧
      Raw21 l.1 l.2 (Sum.elim y (v ∘ fun i => fullEquiv J e x (.inl ((bEquiv x).symm i))))) :
    let j := recursionReindexB (fullEquiv J e x) (extraBase x (m+1)) (pEquiv J e x).symm
    let dst := recursionDestinationB j g
    ∃ (b : Pair21 (bSize x + (m+1)) (pSize J e x)) (k : ℕ),
      b.1.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.1 ∧
      b.2.map (decodeEquation (layerCoeff F cs f N a.1)) = dst.2 ∧
      read21 J F cs f N e z P rep ⟨x,a⟩ k =
        some (d,⟨.inr (bSize x + (m+1),pSize J e x),a.1,b⟩) := by
  intro j dst
  refine geometricHit21 J F cs f N e z P rep hc x a m d dst l g degree graph ?_
  intro v y hy
  obtain ⟨hv, hl⟩ := image v y hy
  exact ⟨hv, hl, (recursionDestinationB_spec j g (Sum.elim y v)).mpr hy⟩

#print axioms recursionHitB
end Q473Plus.Effect.FiniteProof.Lift19
