import Q473.PrimeBridge.TorusLevels
import Q473.PrimeBridge.Lift
import Q473.Variety.CompatibleMatrix

namespace Q473.PrimeBridge.Period1735
open Q473.Main Q473.Variety Q473.DepthBridge

variable {K : Type} [Field K] (A : AbelianVariety K)
    (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2 * A.dim) → Additive Circle))
    (p : ℕ) [Fact p.Prime]

include e in
theorem algebraic (j : ℕ) (z : A.ComplexPoints ι) (hz : p^j • z = 0) :
    ∃! x : ↥(division A.Points (p^j)), A.toComplex ι x.val = z := by
  have hp := pow_pos (Fact.out : p.Prime).pos j
  let w : ↥(division (Fin (2 * A.dim) → Additive Circle) (p^j)) :=
    ⟨e z, by change p^j • e z = 0; rw [← map_nsmul, hz, map_zero]⟩
  obtain ⟨x, hx⟩ := (A.torusComparison ι e (p^j) hp).surjective w
  have h : A.toComplex ι x.val = z := by
    apply e.injective
    exact congrArg (fun t : ↥(division (Fin (2 * A.dim) → Additive Circle) (p^j)) => t.val) hx
  exact ⟨x, h, fun y hy => Subtype.ext (A.toComplex_injective ι (hy.trans h.symm))⟩

theorem natural (j : ℕ) (hj : 0 < j)
    (M : Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℤ)
    (x y : killedBy A.Points p j)
    (h : ∀ i, e (A.toComplex ι y.val) i = ∑ k, M i k • e (A.toComplex ι x.val) k) :
    (M.map (Int.castRingHom (ZMod (p^j)))).mulVec
      ((torusLevels A ι e p).coord j hj x) = (torusLevels A ι e p).coord j hj y :=
  A.divisionEquiv_matrix ι e M (p^j) (pow_pos (Fact.out : p.Prime).pos j) x y h

theorem tate_coordinates (x : ∀ j : ℕ, 0 < j → killedBy A.Points p j)
    (hx : ∀ (m n : ℕ) (hm : 0 < m) (h : m ≤ n),
      p^(n-m) • (x n (lt_of_lt_of_le hm h)).val = (x m hm).val) :
    ∃! v : Fin (2*A.dim) → ℤ_[p], ∀ j hj i,
      PadicInt.toZModPow j (v i) = (torusLevels A ι e p).coord j hj (x j hj) i := by
  have lift (i : Fin (2*A.dim)) := existsUnique_padic_lift (p := p)
    (fun j hj => (torusLevels A ι e p).coord j hj (x j hj) i)
    (fun m n hm h => (torusLevels A ι e p).compatible m n hm h (x n (lt_of_lt_of_le hm h)) (x m hm) (hx m n hm h) i)
  choose v hv using fun i => (lift i).exists
  refine ⟨v, fun j hj i => hv i j hj, ?_⟩
  intro w hw
  funext i
  exact (lift i).unique (fun j hj => hw j hj i) (hv i)

end Q473.PrimeBridge.Period1735
#print axioms Q473.PrimeBridge.Period1735.algebraic
#print axioms Q473.PrimeBridge.Period1735.natural
#print axioms Q473.PrimeBridge.Period1735.tate_coordinates

