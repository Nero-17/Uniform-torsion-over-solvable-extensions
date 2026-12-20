import HilbertTheta
import HilbertReal24Laws

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HilbertGroup

section
variable {G A S T : Scheme.{0}} {h : A ⟶ S} {b : T ⟶ S}

def graphMultipleWitness (p : G ⟶ pullback h h) (third : G ⟶ A)
    (z : S ⟶ A) (hz : z ≫ h = 𝟙 S) (x : Point h b) : ℕ → Point h b → Prop
  | 0, y => y = unitPoint z hz b
  | n+1, y => ∃ w : Point h b, graphMultipleWitness p third z hz x n w ∧
      graphTriple24 p third w x y

theorem graphMultipleWitness_eq (p : G ⟶ pullback h h) (third : G ⟶ A)
    (a : pullback h h ⟶ A) (ha : a ≫ h = pullback.fst h h ≫ h) (eq : p ≫ a = third)
    (z : S ⟶ A) (hz : z ≫ h = 𝟙 S) (x : Point h b) (n : ℕ) (y : Point h b)
    (hy : graphMultipleWitness p third z hz x n y) : y = multiple a ha z hz x n := by
  induction n generalizing y with
  | zero => simpa only [graphMultipleWitness, multiple] using hy
  | succ n ih =>
    rw [graphMultipleWitness] at hy
    obtain ⟨w,hw,u,hp,ht⟩ := hy
    rw [multiple, ← ih w hw]
    apply Subtype.ext
    change y.val = pullback.lift w.val x.val (w.property.trans x.property.symm) ≫ a
    rw [← hp, Category.assoc, eq, ht]
end

theorem monoModelGraphPrincipal {G A S D : Scheme.{0}} (h : A ⟶ S) (d : D ⟶ S)
    {K : Type} [Field K] [CharZero K]
    (s : S ⟶ Spec (.of K)) [IsSeparated d]
    [IsSeparated h] [QuasiCompact h] [LocallyOfFiniteType h]
    [IsIntegral A] [IsIntegral D] [Smooth (h ≫ s)] [Smooth (d ≫ s)] (refs : SchemeCitations)
    (a : pullback h h ⟶ A) (ha : a ≫ h = pullback.fst h h ≫ h)
    (p : G ⟶ pullback h h) (third : G ⟶ A) (eq : p ≫ a = third)
    (z : S ⟶ A) (hz : z ≫ h = 𝟙 S)
    (multiplicationTheorem : ∀ n : ℕ, 0 < n →
      Etale (HilbertGroup.multiplication a ha z hz n).val ∧
      IsFinite (HilbertGroup.multiplication a ha z hz n).val)
    (N : ℕ) (pos : 0 < N)
    (φ : A ⟶ D) (hφ : φ ≫ d = h)
    (e : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S),
      HilbertFibre h b ≃ HilbertFibre d b)
    (hyperplane : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S)
      (x : HilbertFibre h b), ∃ y : HilbertFibre h b, graphMultipleWitness p third z hz x (2*N) y ∧
      (e L b y).val = x.val ≫ φ) :
    ∃! ψ : A ⟶ D, (HilbertGroup.multiplication a ha z hz (2*N)).val ≫ ψ = φ ∧
      ψ ≫ d = h ∧ IsIso ψ ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (x : Spec (.of L) ⟶ A),
        x ≫ ψ = (e L (x ≫ h) ⟨x,rfl⟩).val := by
  refine hilbert_theta_principal h d s refs a ha z hz multiplicationTheorem N pos φ hφ e ?_
  intro L _ _ b x
  obtain ⟨y,hy,hyφ⟩ := hyperplane L b x
  rw [← graphMultipleWitness_eq p third a ha eq z hz x (2*N) y hy]
  exact hyφ

end Q473Plus.Effect.Payload
