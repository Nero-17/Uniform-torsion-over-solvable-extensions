import AtlasStrat23Inherit
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload MvPolynomial CategoryTheory AlgebraicGeometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {K B T : Type} [Field K]

def chartOpenSub24 (q : MvPolynomial (B ⊕ T) K) :
    MvPolynomial (Option (B ⊕ T)) K →ₐ[K] MvPolynomial (Option (B ⊕ T)) K :=
  aeval (fun i => Option.elim i (X none * rename some q) (fun j => X (some j)))

theorem chartOpenSub_none24 (q : MvPolynomial (B ⊕ T) K) :
    chartOpenSub24 q (X none) = X none * rename some q := by
  simp [chartOpenSub24, Option.elim]

theorem chartOpenSub_rename24 (q a : MvPolynomial (B ⊕ T) K) :
    chartOpenSub24 q (rename some a) = rename some a := by
  have h : (chartOpenSub24 q).comp (rename (some : B ⊕ T → Option (B ⊕ T))) = rename some := by
    ext i
    simp [chartOpenSub24, Option.elim]
  exact DFunLike.congr_fun h a

theorem chartOpenSub_le24 (E : List (MvPolynomial (B ⊕ T) K)) (q g : MvPolynomial (B ⊕ T) K) :
    chartIdeal E g ≤ Ideal.comap (chartOpenSub24 q).toRingHom (chartIdeal E (q*g)) := by
  apply Ideal.span_le.mpr
  intro t ht
  change chartOpenSub24 q t ∈ chartIdeal E (q*g)
  rcases ht with rfl | ⟨u,hu,rfl⟩
  · rw [map_sub, map_mul, chartOpenSub_none24, chartOpenSub_rename24, map_one, mul_assoc, ← map_mul]
    exact Ideal.subset_span (Or.inl rfl)
  · rw [chartOpenSub_rename24]
    exact Ideal.subset_span (Or.inr ⟨u,hu,rfl⟩)

def chartOpenMap24 (E : List (MvPolynomial (B ⊕ T) K)) (q g : MvPolynomial (B ⊕ T) K) :
    (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) →ₐ[K]
      (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E (q*g)) := by
  refine Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K (chartIdeal E (q*g))).comp (chartOpenSub24 q)) ?_
  intro a ha
  change Ideal.Quotient.mk (chartIdeal E (q*g)) (chartOpenSub24 q a) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (chartOpenSub_le24 E q g ha)

theorem chartOpenMap_rename24 (E : List (MvPolynomial (B ⊕ T) K)) (q g a : MvPolynomial (B ⊕ T) K) :
    chartOpenMap24 E q g (Ideal.Quotient.mk (chartIdeal E g) (rename some a)) =
      Ideal.Quotient.mk (chartIdeal E (q*g)) (rename some a) := by
  change Ideal.Quotient.mk (chartIdeal E (q*g)) (chartOpenSub24 q (rename some a)) = _
  rw [chartOpenSub_rename24]

theorem chartOpenMap_none24 (E : List (MvPolynomial (B ⊕ T) K)) (q g : MvPolynomial (B ⊕ T) K) :
    chartOpenMap24 E q g (Ideal.Quotient.mk (chartIdeal E g) (X none)) =
      Ideal.Quotient.mk (chartIdeal E (q*g)) (X none) * Ideal.Quotient.mk (chartIdeal E (q*g)) (rename some q) := by
  change Ideal.Quotient.mk (chartIdeal E (q*g)) (chartOpenSub24 q (X none)) = _
  rw [chartOpenSub_none24, map_mul]

theorem chartOpenMapSquare24 (E : List (MvPolynomial (B ⊕ T) K)) (q g : MvPolynomial (B ⊕ T) K) :
    Spec.map (CommRingCat.ofHom (chartOpenMap24 E q g).toRingHom) ≫
      (chartFamily E g).π = (chartFamily E (q*g)).π := by
  let jA := (Ideal.Quotient.mkₐ K (chartIdeal E g)).comp
    (rename (fun i : B => (some (Sum.inl i) : Option (B ⊕ T))))
  let jC := (Ideal.Quotient.mkₐ K (chartIdeal E (q*g))).comp
    (rename (fun i : B => (some (Sum.inl i) : Option (B ⊕ T))))
  have e : (chartOpenMap24 E q g).comp jA = jC := by
    ext i
    simpa only [jA,jC,AlgHom.comp_apply,rename_X,Ideal.Quotient.mkₐ_eq_mk] using
      chartOpenMap_rename24 E q g (X (Sum.inl i))
  change Spec.map (CommRingCat.ofHom (chartOpenMap24 E q g).toRingHom) ≫
    Spec.map (CommRingCat.ofHom jA.toRingHom) = Spec.map (CommRingCat.ofHom jC.toRingHom)
  rw [← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((chartOpenMap24 E q g).comp jA).toRingHom) = _
  rw [e]

#print axioms chartOpenMapSquare24
end
end Q473Plus.Effect.FiniteProof.Strat23Support
