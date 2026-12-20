import AtlasSection21Dual
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open KaehlerDifferential
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 4200
variable {L R F : Type} [Field L] [CommRing R] [Field F] [Algebra L R]
    [Algebra L F] [Algebra R F] [IsScalarTower L R F] {m r : ℕ}

theorem section_transition_affine22 (x : Fin m → R)
    (B : Module.Basis (Fin m) R (KaehlerDifferential L R))
    (hb : ∀ k, B k = D L R (x k))
    (δ : Fin m → Derivation L R R)
    (dual : ∀ i j, δ i (x j) = if j=i then 1 else 0) (p : R) :
    D L F (algebraMap R F p) = ∑ k, algebraMap R F (δ k p) • D L F (algebraMap R F (x k)) := by
  have coord (i : Fin m) : B.repr (D L R p) i = δ i p := by
    have hd := congrArg (δ i).liftKaehlerDifferential (B.sum_repr (D L R p))
    simpa [hb,dual,smul_eq_mul,mul_ite] using hd
  have hd := congrArg (KaehlerDifferential.map L L R F) (B.sum_repr (D L R p))
  simp only [map_sum,map_smul,hb,KaehlerDifferential.map_D,coord] at hd
  symm
  simpa only [IsScalarTower.algebraMap_smul] using hd

noncomputable def section_transition_matrix22 (δ : Fin m → Derivation L R R)
    (P Q : Fin r → Fin m → R) : Fin r → Matrix (Fin m) (Fin m) F :=
  fun j k l => algebraMap R F (δ k (P j l) * Q j l - P j l * δ k (Q j l)) /
    (algebraMap R F (Q j l)) ^ 2

theorem section_transition22 (x : Fin m → R)
    (B : Module.Basis (Fin m) R (KaehlerDifferential L R))
    (hb : ∀ k, B k = D L R (x k))
    (δ : Fin m → Derivation L R R)
    (dual : ∀ i j, δ i (x j) = if j=i then 1 else 0)
    (y : Fin r → Fin m → F) (P Q : Fin r → Fin m → R)
    (hn : ∀ j l, algebraMap R F (Q j l) ≠ 0)
    (eq : ∀ j l, y j l * algebraMap R F (Q j l) = algebraMap R F (P j l)) :
    ∀ j l, D L F (y j l) = ∑ k, section_transition_matrix22 (F:=F) δ P Q j k l •
      D L F (algebraMap R F (x k)) := by
  intro j l
  have h := congrArg (D L F) (eq j l)
  rw [Derivation.leibniz,section_transition_affine22 x B hb δ dual (P j l),
    section_transition_affine22 x B hb δ dual (Q j l)] at h
  have step := eq_sub_of_add_eq' h
  have cancel : Function.Injective (fun v : KaehlerDifferential L F => algebraMap R F (Q j l) • v) := by
    intro a b heq
    have hh := congrArg (fun v : KaehlerDifferential L F => (algebraMap R F (Q j l))⁻¹ • v) heq
    simpa only [inv_smul_smul₀ (hn j l)] using hh
  apply cancel
  dsimp only
  rw [step]
  simp only [Finset.smul_sum,← mul_smul,← Finset.sum_sub_distrib,← sub_smul]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  change _ = _ * (algebraMap R F (δ k (P j l) * Q j l - P j l * δ k (Q j l)) /
    (algebraMap R F (Q j l)) ^ 2)
  rw [map_sub,map_mul,map_mul,← eq j l]
  field_simp [hn j l]

#print axioms section_transition_affine22
#print axioms section_transition22
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags


