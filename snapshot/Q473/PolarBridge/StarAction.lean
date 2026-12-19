import Q473.PolarBridge.Action

namespace Q473.PolarBridge

open Matrix Q473.Polar

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [NormedRing A] [Algebra ℚ A] {P : ℕ}

/-- A two-by-two endomorphism matrix acting on two entries of a column. -/
def pairAction (M : Matrix (Fin 2) (Fin 2) A) (u : A × A) : A × A :=
  (M 0 0 * u.1 + M 0 1 * u.2, M 1 0 * u.1 + M 1 1 * u.2)

theorem stackPair_pairAction (ρ : A →+* Matrix ι ι ℝ)
    (M : Matrix (Fin 2) (Fin 2) A) (u : A × A) :
    stackPair ρ.toAddMonoidHom (pairAction M u) =
      blockRealization ρ M * stackPair ρ.toAddMonoidHom u := by
  change rowPair (ρ (M 0 0 * u.1 + M 0 1 * u.2)) (ρ (M 1 0 * u.1 + M 1 1 * u.2)) =
    fromBlocks (ρ (M 0 0)) (ρ (M 0 1)) (ρ (M 1 0)) (ρ (M 1 1)) * rowPair (ρ u.1) (ρ u.2)
  simp only [map_add, map_mul, fromBlocks_rowPair]

noncomputable def fourAction (F : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) A))
    (x : Fin 4 → A) : Fin 4 → A :=
  pairEquiv A
    (pairAction (F 0 0) (x 0, x 1) + pairAction (F 0 1) (x 2, x 3),
     pairAction (F 1 0) (x 0, x 1) + pairAction (F 1 1) (x 2, x 3))

theorem endColumn_fourAction (ρ : A →+* Matrix ι ι ℝ)
    (F : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) A)) (x : Fin 4 → A) :
    endColumn ρ (fourAction F x) =
      blockRealization (blockRealization ρ) F * endColumn ρ x := by
  change rowPair
    (stackPair ρ.toAddMonoidHom
      (pairAction (F 0 0) (x 0, x 1) + pairAction (F 0 1) (x 2, x 3)))
    (stackPair ρ.toAddMonoidHom
      (pairAction (F 1 0) (x 0, x 1) + pairAction (F 1 1) (x 2, x 3))) =
    fromBlocks (blockRealization ρ (F 0 0)) (blockRealization ρ (F 0 1))
      (blockRealization ρ (F 1 0)) (blockRealization ρ (F 1 1)) *
    rowPair (stackPair ρ.toAddMonoidHom (x 0, x 1)) (stackPair ρ.toAddMonoidHom (x 2, x 3))
  simp only [map_add, stackPair_pairAction, fromBlocks_rowPair]

/-- A polarized isomorphism in the endomorphism algebra gives the norm
identity required by the intersection-lattice argument. -/
theorem fourT_gram_isometry [StarRing A] (ρ : A →+* Matrix ι ι ℝ)
    (hρ : ∀ v, ρ (star v) = (ρ v)ᵀ) (hn : ∀ v, trace ((ρ v)ᵀ * ρ v) = ‖v‖ ^ 2)
    (s t : PolarPrime P) (z : A) (Z : (A × A) →+ (A × A))
    (hZ : ∀ u, Z u = (z * u.2, -star z * u.1))
    (Hs Ht F : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) A))
    (hs : star (polarNumerator (s.p : ℤ) s.a s.c (skewBlock z)) *
          polarNumerator (s.p : ℤ) s.a s.c (skewBlock z) = ((s.p : ℤ) ^ 2) • Hs)
    (ht : star (polarNumerator (t.p : ℤ) t.a t.c (skewBlock z)) *
          polarNumerator (t.p : ℤ) t.a t.c (skewBlock z) = ((t.p : ℤ) ^ 2) • Ht)
    (hF : star F * Ht * F = Hs)
    (f : (Fin 4 → A) ≃ₗ[ℚ] (Fin 4 → A)) (hf : ∀ x, f x = fourAction F x)
    (x : Fin 4 → A) :
    ∑ k, ‖fourT Z t (f x) k‖ ^ 2 = ∑ k, ‖fourT Z s x k‖ ^ 2 := by
  have hZ' : ∀ u, stackPair ρ.toAddMonoidHom (Z u) =
      blockRealization ρ (skewBlock z) * stackPair ρ.toAddMonoidHom u := by
    intro u
    rw [hZ, stackPair_skewBlock]
  have hsp : (s.p : ℤ) ≠ 0 := by exact_mod_cast s.prime.ne_zero
  have htp : (t.p : ℤ) ≠ 0 := by exact_mod_cast t.prime.ne_zero
  have h := congrArg (blockRealization (blockRealization ρ)) hF
  rw [map_mul, map_mul, blockRealization_star _ (blockRealization_star ρ hρ),
    blockRealization_gram _ (blockRealization_star ρ hρ) hsp s.a s.c (skewBlock z) Hs hs,
    blockRealization_gram _ (blockRealization_star ρ hρ) htp t.a t.c (skewBlock z) Ht ht] at h
  simp only [Int.cast_natCast] at h
  exact endColumn_isometry ρ hn _ _ _ h (fourT Z s) (fourT Z t) f
    (endColumn_fourT ρ Z _ hZ' s) (endColumn_fourT ρ Z _ hZ' t)
    (fun y => by rw [hf, endColumn_fourAction]) x

end Q473.PolarBridge
