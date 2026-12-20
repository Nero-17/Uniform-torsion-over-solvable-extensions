import TowerEnd24RunFourth
import MetricRosati
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Effect.Payload CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.RankTables
theorem fourth_weil_ros {K E D : Type} [Field K] [Ring E] [StarRing E]
    [AddCommGroup D] (X : AbelianVariety K)
    (identify : E ≃+* ↥(geometricEndRing X))
    (p : X.Points ≃+ D)
    (dual : E → D → D)
    (transport : ∀ f, ∃ g : E, ∀ x, p ((identify g).val x) = dual f (p x))
    (W : ℕ → Type) (pair : ∀ n, X.Points → D → W n)
    (adj : ∀ n f (x y : ↥(division X.Points (3^n))),
      pair n ((identify f).val x.val) (p y.val) =
        pair n x.val (p ((identify (star f)).val y.val)))
    (functorial : ∀ n f (x y : ↥(division X.Points (3^n))),
      pair n ((identify f).val x.val) (p y.val) = pair n x.val (dual f (p y.val)))
    (right : ∀ (n : ℕ) (a b : X.Points), (3:ℕ)^n • a = 0 → (3:ℕ)^n • b = 0 →
      (∀ x : ↥(division X.Points (3^n)), pair n x.val (p a) = pair n x.val (p b)) → a = b)
    (detect : ∀ f g : E, (∀ (n : ℕ) (y : ↥(division X.Points (3^n))),
      (identify f).val y.val = (identify g).val y.val) → f = g) :
    ∀ f x, p ((identify (star f)).val x) = dual f (p x) := by
  have h := rosati_of_weil_levels X identify p.toAddMonoidHom
    (fun x hx => p.injective ((show p x = 0 from hx).trans (map_zero p).symm))
    dual transport W pair adj functorial right detect
  intro f x
  obtain ⟨y, hy⟩ := p.surjective (dual f (p x))
  exact (congrArg p (h f x y hy)).trans hy

variable {K E Z H D k : Type} [Field K] [NumberField K] [Ring E] [StarRing E]
  [AddCommGroup D] [Field k] [NumberField k]
  {Target : Scheme.{0}} {q : Target ⟶ Spec (.of k)}

theorem tower24_run_fourth_weil (A : AbelianVariety K) (B : BinaryProduct A A)
    (P : BinaryProduct B.variety B.variety) (identify : E ≃+* ↥(geometricEndRing P.variety))
    (p : P.variety.Points ≃+ D) (dual : E → D → D)
    (b : Z → E) (m : Z → H → P.variety.Points)
    (transport : ∀ f, ∃ g : E, ∀ x, p ((identify g).val x) = dual f (p x))
    (W : ℕ → Type) (pair : ∀ n, P.variety.Points → D → W n)
    (adj : ∀ n f (x y : ↥(division P.variety.Points (3^n))),
      pair n ((identify f).val x.val) (p y.val) =
        pair n x.val (p ((identify (star f)).val y.val)))
    (functorial : ∀ n f (x y : ↥(division P.variety.Points (3^n))),
      pair n ((identify f).val x.val) (p y.val) = pair n x.val (dual f (p y.val)))
    (right : ∀ (n : ℕ) (a b : P.variety.Points), (3:ℕ)^n • a = 0 → (3:ℕ)^n • b = 0 →
      (∀ x : ↥(division P.variety.Points (3^n)), pair n x.val (p a) = pair n x.val (p b)) → a = b)
    (detect : ∀ f g : E, (∀ (n : ℕ) (y : ↥(division P.variety.Points (3^n))),
      (identify f).val y.val = (identify g).val y.val) → f = g)
    (N : ℕ) [NeZero N] (F : FineHilbertRepresentation q) {d r : ℕ}
    (e : ↥(division A.Points N) ≃ (Fin r → ZMod N)) (small : Module.finrank ℚ K ≤ d)
    (cont : ∀ x : ↥(division A.Points N),
      IsOpen {a : Field.absoluteGaloisGroup K | a • x.val = x.val})
    (classify : MetricFixedClassification P.variety N F
      (Quotient (metricGroundSetoid P.variety identify p dual (metricLevelStabilizer P.variety N) b m (by exact fourth_weil_ros P.variety identify p dual transport W pair adj functorial right detect))))
    {Dmax : ℕ} (degree : d*((N^r)^(N^r)) ≤ Dmax)
    (Hit : ℕ → ℕ → ℕ → Prop) [∀ m d, DecidablePred (Hit m d)]
    (cost : ℕ → ℕ → ℕ → ℕ) (existsHit : ∀ m d, ∃ n, Hit m d n)
    (search : ∃ n, Hit A.dim d n ∧ (∀ j < n, ¬ Hit A.dim d j) ∧
      ∀ (M : Type) [Field M] [Algebra k M] [FiniteDimensional k M],
      Module.finrank k M ≤ Dmax →
      ∀ (V : Type) (_ : V ↪ F.Family (Spec.map (CommRingCat.ofHom (algebraMap k M)))),
        Finite V ∧ Nat.card V ≤ cost A.dim d n) :
    Finite (Quotient (metricMarkedSetoid P.variety identify p dual b m (by exact fourth_weil_ros P.variety identify p dual transport W pair adj functorial right detect))) ∧
    Nat.card (Quotient (metricMarkedSetoid P.variety identify p dual b m (by exact fourth_weil_ros P.variety identify p dual transport W pair adj functorial right detect))) ≤
      tower24_run_count Hit cost existsHit A.dim d := by
  exact tower24_run_fourth_class A B P identify p dual b m
    (fourth_weil_ros P.variety identify p dual transport W pair adj functorial right detect)
    N F e small cont classify degree Hit cost existsHit search

#print axioms tower24_run_fourth_weil
end Q473Plus.Effect.RankTables
