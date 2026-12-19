import Q473Plus.Effect.RankedTower
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (P : Ranked K → Prop)

def measure (x : Subtype P) := x.val.rank

theorem restrict_power (A : Subtype P) (n : ℕ) (b : Smaller rank A.val)
    (f : ℕ → Smaller rank A.val)
    (valid : P b.val) (good : ∀ i < n, P (f i).val)
    (rep : ∀ k, A.val.family.occurs k →
      Represents (fun c : Smaller rank A.val => c.val.family.occurs) (.power n b f) k) :
    ∃ s : Strata (Smaller (measure P) A), ∀ k, A.val.family.occurs k →
      Represents (fun c : Smaller (measure P) A => c.val.val.family.occurs) s k := by
  let base : Smaller (measure P) A := ⟨⟨b.val,valid⟩,b.property⟩
  let part : ℕ → Smaller (measure P) A := fun i =>
    if h : i < n then ⟨⟨(f i).val,good i h⟩,(f i).property⟩ else base
  refine ⟨.power n base part,?_⟩
  intro k hk
  cases rep k hk with
  | power s op hbase fibre top =>
    refine Represents.power s op hbase ?_ top
    intro xs hx ho
    obtain ⟨a,occ,sub⟩ := fibre xs hx ho
    refine ⟨a,?_,sub⟩
    dsimp only [part]
    simp only [hx, ↓reduceDIte]
    exact occ

theorem count_domain (split : ∀ a, Strata (Smaller (measure P) a))
    (decompose : ∀ (a : Subtype P) k, a.val.family.occurs k →
      Represents (fun b : Smaller (measure P) a => b.val.val.family.occurs) (split a) k)
    (a : Subtype P) {b : Spec (CommRingCat.of K) ⟶ a.val.family.B} (hb : a.val.family.valid b) :
    Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤
      countFamilies (measure P) split a :=
  GeometricFamily.count (fun x : Subtype P => x.val.family) (measure P) split decompose a hb
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
