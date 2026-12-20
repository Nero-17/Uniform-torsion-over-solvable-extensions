import AtlasSection22Code
import AtlasSection22DetQuery
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Module KaehlerDifferential Atlas Atlas.Query
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 4200
variable {K R F : Type} [Field K] [Algebra K ℂ] [CommRing R] [IsDomain R]
    [Algebra ℂ R] [Field F] [Algebra ℂ F] [Algebra R F] [IsScalarTower ℂ R F]
    [IsFractionRing R F] {r p m c : ℕ}

omit [Algebra ℂ F] in theorem transition_unique23 {M : Type} [AddCommGroup M] [Module F M]
    (B : Module.Basis (Fin m) F M) (a b : Fin m → F)
    (h : (∑ k, a k • B k) = ∑ k, b k • B k) :
    ∀ k, a k = b k := by
  intro k
  have eq := congrArg (B.coord k) h
  simpa [map_sum,map_smul,Module.Basis.coord_apply,Module.Basis.repr_self,
    Finsupp.single_apply,smul_eq_mul,mul_ite] using eq

theorem CrossCode22.original23 (code : CrossCode22 K r p c)
    (test : SectionTest21 K r p m c) (z : Fin c → ℂ)
    (S N : Fin r → Fin m → Formula K (Fin p ⊕ Fin c))
    (x : Fin p → R) (full : Algebra.adjoin ℂ (Set.range x) = ⊤)
    (rel : relations x ((test.E code.i).map (specializeGraphParameter z)))
    (pass : Query.holds id test.query z)
    (y : Fin r → Fin m → F)
    (hn : ∀ j l, algebraMap R F (chartExpression x (specializeGraphParameter z (N j l))) ≠ 0)
    (eq : ∀ j l, y j l * algebraMap R F (chartExpression x (specializeGraphParameter z (N j l))) =
      algebraMap R F (chartExpression x (specializeGraphParameter z (S j l))))
    (T : Fin r → Matrix (Fin m) (Fin m) F)
    (mat : ∀ j l, KaehlerDifferential.D ℂ F (y j l) = ∑ k, T j k l •
      KaehlerDifferential.D ℂ F (algebraMap R F (x (test.f code.i k))))
    (ht : let ev := fun q => algebraMap R F (chartExpression x (specializeGraphParameter (K:=K) z q))
          ∀ j, ev (code.T j) = (T j).det * ev code.D) :
    Query.holds id (detQuery22 (test.E code.i) (test.V code.i) S N code.T code.D) z := by
  have hz : algebraMap ℂ ℂ ∘ z = z := by funext i; rfl
  rw [← hz] at pass ⊢
  rw [SectionTest21.query,Query.holds] at pass
  have frames := pass.2
  rw [overlapConj_base] at frames
  obtain ⟨B,hB⟩ := frameTest19_realize z (test.E code.i) (test.f code.i) (test.V code.i)
    (test.B code.i) (test.A code.i) x full rel (frames code.i)
  let b := overlapBasis F (nonZeroDivisors R) B
  have hb (k : Fin m) : b k = KaehlerDifferential.D ℂ F (algebraMap R F (x (test.f code.i k))) :=
    overlapBasis_D F (nonZeroDivisors R) B (x ∘ test.f code.i) hB k
  have tan := section_tangent22 z (test.E code.i) (test.f code.i) (test.V code.i)
    (test.B code.i) (test.A code.i) x full rel (frames code.i) y S N hn eq
  apply (detQuery22_iff (Ω := ℂ) z (test.E code.i) (test.V code.i) S N code.T code.D
    x full rel (IsFractionRing.injective R F) hn).mpr
  intro ev j
  let A := Matrix.of fun k l => ev (transitionNumerator22 (test.V code.i k) (S j l) (N j l)) /
    (ev (N j l)) ^ 2
  have same : T j = A := by
    ext k l
    apply transition_unique23 b (fun t => T j t l) (fun t => A t l) _ k
    simp only [hb]
    exact (mat j l).symm.trans (tan j l)
  exact (ht j).trans (congrArg (fun M : Matrix (Fin m) (Fin m) F => M.det * ev code.D) same)
#print axioms transition_unique23
#print axioms CrossCode22.original23
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

