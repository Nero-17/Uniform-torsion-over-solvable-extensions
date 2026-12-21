import AtlasStrat23Eval
import AtlasStrat23Occurs

namespace Q473Plus.Effect.FiniteProof.Strat22
open CategoryTheory AlgebraicGeometry MvPolynomial Extend19 Payload
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {K B T : Type} [Field K]
    (E G : List (MvPolynomial (B ⊕ T) K)) (u : B → K) (s : Finset (T → K))

theorem innerPathPointEval55 (x : T → K) (h : satisfies E G (Sum.elim u x)) :
    ∃ φ : (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E G.prod) →ₐ[K] K,
      ∀ i : B ⊕ T, φ (Ideal.Quotient.mkₐ K (chartIdeal E G.prod) (X (some i))) =
        Sum.elim u x i := by
  have nonzero : eval (Sum.elim u x) G.prod ≠ 0 := by
    have hn := h.2
    clear h
    induction G with
    | nil => simp
    | cons q qs ih =>
      rw [List.prod_cons,map_mul]
      exact mul_ne_zero (hn q List.mem_cons_self)
        (ih (fun p hp => hn p (List.mem_cons_of_mem _ hp)))
  obtain ⟨φ,hφ⟩ := (chartEval_iff E G.prod (Sum.elim u x)).mpr
    ⟨fun p hp => by rw [aeval_eq_eval]; exact h.1 p hp,
      by rw [aeval_eq_eval]; exact nonzero⟩
  exact ⟨φ,fun i => by simpa only [rename_X,aeval_X] using hφ (X i)⟩

theorem innerPathChartPoints55
    (sat : ∀ x ∈ s, satisfies E G (Sum.elim u x)) :
    (chartFamily E G.prod).occurs s.card := by
  classical
  let b := Spec.map (CommRingCat.ofHom (aeval (R := K) u).toRingHom)
  have valid : (chartFamily E G.prod).valid b := by
    refine ⟨?_,trivial⟩
    change Spec.map (CommRingCat.ofHom (aeval (R := K) u).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial B K))) = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext (fun x => (aeval (R := K) u).commutes x)
  choose φ hφ using fun x : ↥s => innerPathPointEval55 E G u x.val (sat x.val x.property)
  let j := (Ideal.Quotient.mkₐ K (chartIdeal E G.prod)).comp
    (rename (fun i : B => some (Sum.inl i)))
  have sq (x : ↥s) : (φ x).comp j = aeval u := by
    ext i
    simp only [j,AlgHom.comp_apply,rename_X,aeval_X]
    exact hφ x (.inl i)
  let pt : ↥s → (chartFamily E G.prod).points b := fun x =>
    ⟨Spec.map (CommRingCat.ofHom (φ x).toRingHom),by
      refine ⟨?_,trivial⟩
      change Spec.map (CommRingCat.ofHom (φ x).toRingHom) ≫
        Spec.map (CommRingCat.ofHom j.toRingHom) = b
      rw [← Spec.map_comp]
      exact congrArg (fun v : MvPolynomial B K →ₐ[K] K =>
        Spec.map (CommRingCat.ofHom v.toRingHom)) (sq x)⟩
  have inj : Function.Injective pt := by
    intro x y h
    have eq : Spec.map (CommRingCat.ofHom (φ x).toRingHom) =
        Spec.map (CommRingCat.ofHom (φ y).toRingHom) := congrArg Subtype.val h
    have maps := congrArg CommRingCat.Hom.hom (Spec.map_injective eq)
    apply Subtype.ext
    funext i
    exact (hφ x (.inr i)).symm.trans ((DFunLike.congr_fun maps
      (Ideal.Quotient.mkₐ K (chartIdeal E G.prod) (X (some (Sum.inr i))))).trans (hφ y (.inr i)))
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  exact ⟨b,valid,⟨⟨pt ∘ e,inj.comp e.injective⟩⟩⟩

#print axioms innerPathPointEval55
#print axioms innerPathChartPoints55
end Q473Plus.Effect.FiniteProof.Strat22
