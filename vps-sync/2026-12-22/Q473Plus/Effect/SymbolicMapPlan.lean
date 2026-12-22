import Q473Plus.Effect.CompileMapPlan
import Q473Plus.Effect.SymbolicLocalFormula
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K L R D : Type} [Field K] [Field L] [CommRing R] [Algebra K R] [Algebra L R]
  [CommRing D] [Algebra L D] [DecidableEq D] [Encodable L] [Encodable K]
  {a : Ranked K} {n m d p : ℕ} (C : SeedAtlas a n)
  (r : Fin m → R) (E : List (Formula K (Fin m)))
  (c : L → Formula K (Fin m)) (v : Fin p → Formula K (Fin m))

def expandForm : Formula L (Fin p) → Formula K (Fin m)
  | .coeff a => c a
  | .var i => v i
  | .sub a b => .sub (expandForm a) (expandForm b)
  | .add a b => .add (expandForm a) (expandForm b)
  | .mul a b => .mul (expandForm a) (expandForm b)

omit [Encodable L] [Encodable K] in
theorem expandForm_spec (y : Fin p → R)
    (hc : ∀ k, chartExpression r (c k) = algebraMap L R k)
    (hv : ∀ i, chartExpression r (v i) = y i)
    (P : Formula L (Fin p)) :
    chartExpression r (expandForm c v P) = chartExpression y P := by
  induction P <;> simp_all only [expandForm,chartExpression]

variable [IsReduced R] [DecidableEq K] (rel : relations r E)
  (edge : Fin C.m → Formula K (Fin m)) (α : L) (u : D) (x : Fin d → D)
  (span : Algebra.adjoin L (Set.range x) = ⊤) (G : Fin d → Formula L (Fin p))

def symbolicMapPlan : AffinePlan K C.m :=
  let z := fun i => expandForm c v (G i)
  let norm := symbolicLocalFormula r E rel
  ⟨m,d,E,fun i => norm (edge i),norm (c α),
    norm (expandForm c z (localFormula x span u).val),fun i => norm (z i)⟩

theorem symbolicMapPlan_eq [DecidableEq R] (φ : C.R →ₐ[K] R)
    (full : Algebra.adjoin K (Set.range r) = ⊤) (y : Fin p → R)
    (hc : ∀ k, chartExpression r (c k) = algebraMap L R k)
    (hv : ∀ i, chartExpression r (v i) = y i)
    (he : ∀ i, chartExpression r (edge i) = φ (C.x i)) :
    symbolicMapPlan C r E c v rel edge α u x span G =
      compileMapPlan C φ r full E α u x span y G := by
  have norm := fun P => symbolicLocalFormula_eq r E rel P full
  have hz := fun i => expandForm_spec r c v y hc hv (G i)
  have hs := expandForm_spec r c _ _ hc hz (localFormula x span u).val
  let read := fun w : R => (localFormula r full w).val
  have norm2 (P : Formula K (Fin m)) (w : R) (hw : chartExpression r P = w) :
      symbolicLocalFormula r E rel P = read w := (norm P).trans (congrArg read hw)
  have eh := fun i => norm2 _ _ (he i)
  have ec := norm2 _ _ (hc α)
  have es := norm2 _ _ hs
  have ez := fun i => norm2 _ _ (hz i)
  simp only [symbolicMapPlan,compileMapPlan,affineEdgeData,eh,ec,es,ez,read]
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
