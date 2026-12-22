import Q473.Variety.Divisibility
import Q473.DepthBridge.GroundMap
import Mathlib.GroupTheory.OrderOfElement
import Q473Plus.Effect.UnpolarizedCatalog
import Q473Plus.ActualCoordinates
import Q473Plus.Effect.TableDegree
import Q473.DepthBridge.ProductGeometry
import Q473.Variety.Exact

namespace Q473Plus.Effect
open Q473.Variety Q473.DepthBridge

/-- Milne, Abelian Varieties, pp. 114–115, Proposition 8.1 and the paragraph
before Theorem 8.2. In characteristic zero the degree equals the cardinality
of the geometric kernel. The factor map is defined over the original field. -/
def MilneKInverse (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ {A B : AbelianVariety K} (f : GroundMap A B), Function.Surjective f.pts →
    ∀ [Finite f.pts.ker], ∃ r : GroundMap B A,
      ∀ x, r.pts (f.pts x) = Nat.card f.pts.ker • x

theorem k_inverse_both (K : Type) [Field K] [NumberField K] (milne : MilneKInverse K)
    {A B : AbelianVariety K} (f : GroundMap A B) (surj : Function.Surjective f.pts)
    [Finite f.pts.ker] : ∃ r : GroundMap B A,
      (∀ x, r.pts (f.pts x) = Nat.card f.pts.ker • x) ∧
      (∀ y, f.pts (r.pts y) = Nat.card f.pts.ker • y) := by
  obtain ⟨r,hr⟩ := milne f surj
  refine ⟨r,hr,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := surj y
  rw [hr,map_nsmul]

theorem point_inverse_unique (K : Type) [Field K] [NumberField K]
    {A B : AbelianVariety K} (f : GroundMap A B) (surj : Function.Surjective f.pts)
    [Finite f.pts.ker] : ∃! r : B.Points →+ A.Points,
      (∀ x, r (f.pts x) = Nat.card f.pts.ker • x) ∧
      (∀ σ : Field.absoluteGaloisGroup K, ∀ y, r (σ • y) = σ • r y) := by
  have surjCopy := surj
  choose s hs using surjCopy
  let t := fun y => Nat.card f.pts.ker • s y
  have ht (x : A.Points) : t (f.pts x) = Nat.card f.pts.ker • x := by
    let z : f.pts.ker := ⟨s (f.pts x) - x, by rw [AddMonoidHom.mem_ker,map_sub,hs,sub_self]⟩
    have hz : Nat.card f.pts.ker • (s (f.pts x) - x) = 0 :=
      congrArg Subtype.val (show Nat.card f.pts.ker • z = 0 from card_nsmul_eq_zero')
    rwa [smul_sub,sub_eq_zero] at hz
  let r : B.Points →+ A.Points :=
    { toFun := t
      map_zero' := by simpa using ht 0
      map_add' := by
        intro y w
        obtain ⟨x,rfl⟩ := surj y
        obtain ⟨z,rfl⟩ := surj w
        rw [← map_add,ht,ht,ht,smul_add] }
  refine ⟨r,⟨ht,?_⟩,?_⟩
  · intro σ y
    obtain ⟨x,rfl⟩ := surj y
    change t (σ • f.pts x) = σ • t (f.pts x)
    rw [← f.equivariant,ht,ht,smul_comm]
  · intro u hu
    apply AddMonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := surj y
    exact (hu.1 x).trans (ht x).symm
end Q473Plus.Effect

noncomputable section
namespace Q473Plus.Effect
open Q473.Main Q473.Variety Q473.DepthBridge Q473.ModelBridge Q473.PrimeBridge CornerTransport RankTables
variable {K : Type} [Field K] {A B Z : AbelianVariety K}

def groundOrder (A : AbelianVariety K) : Subring (AddMonoid.End A.Points) where
  carrier := {z | ∃ t : GroundMap A A, t.pts = z}
  zero_mem' := ⟨⟨fun _ => 0, by intros; simp⟩, rfl⟩
  one_mem' := ⟨GroundMap.times A 1, by ext x; simp; rfl⟩
  add_mem' := by
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨⟨fun T => u.app T + v.app T, by intros; simp [u.natural,v.natural]⟩,rfl⟩
  neg_mem' := by
    rintro _ ⟨u,rfl⟩
    exact ⟨⟨fun T => -u.app T, by intros; simp [u.natural]⟩,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u.comp v,rfl⟩

structure GroundFactor (A Z : AbelianVariety K) where
  inc : GroundMap A Z
  proj : GroundMap Z A
  split : ∀ x, proj.pts (inc.pts x) = x

namespace GroundFactor
def left (P : BinaryProduct A B) : GroundFactor A P.variety :=
  ⟨P.inl,P.fst,fun x => by rw [P.fst_apply,P.inl_apply]⟩
def right (P : BinaryProduct A B) : GroundFactor B P.variety :=
  ⟨P.inr,P.snd,fun x => by rw [P.snd_apply,P.inr_apply]⟩
def first (P : FinitePower A 4) : GroundFactor A P.variety :=
  ⟨P.inc 0,P.proj 0,fun x => by rw [P.proj_apply,P.inc_apply,Pi.single_eq_same]⟩
def trans (i : GroundFactor A B) (j : GroundFactor B Z) : GroundFactor A Z :=
  ⟨j.inc.comp i.inc,i.proj.comp j.proj,fun x => by simp only [GroundMap.comp_pts,j.split,i.split]⟩
variable (i : GroundFactor A Z) (j : GroundFactor B Z)
def e : groundOrder Z := ⟨(i.inc.comp i.proj).pts,_,rfl⟩
def embed (t : GroundMap A B) : groundOrder Z :=
  ⟨(j.inc.comp (t.comp i.proj)).pts,_,rfl⟩
theorem idem : i.e * i.e = i.e := by
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  change i.inc.pts (i.proj.pts (i.inc.pts (i.proj.pts x))) = _
  rw [i.split]
  rfl

theorem corner (t : GroundMap A B) : j.e * i.embed j t * i.e = i.embed j t := by
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  change j.inc.pts (j.proj.pts (j.inc.pts (t.pts (i.proj.pts (i.inc.pts (i.proj.pts x)))))) = _
  rw [i.split,j.split]
  rfl

theorem inverse (t : GroundMap A B) (r : GroundMap B A) (a : ℕ)
    (h : ∀ x, r.pts (t.pts x) = a • x) :
    j.embed i r * i.embed j t = a • i.e := by
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  change i.inc.pts (r.pts (j.proj.pts (j.inc.pts (t.pts (i.proj.pts x))))) =
    a • i.inc.pts (i.proj.pts x)
  rw [j.split,h,map_nsmul]

theorem projected [NumberField K] (analytic : GeometricUniformisation)
    (m : ℕ) (hm : 0 < m) :
    {P : Z.Points | i.e • P = P ∧ m • P = 0}.Finite ∧
    {P : Z.Points | i.e • P = P ∧ m • P = 0}.ncard ≤ m ^ (2 * A.dim) := by
  obtain ⟨ι,u,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 A
  obtain ⟨hf,hcard⟩ := A.division_card_eq ι u m hm
  let S := {P : Z.Points | i.e • P = P ∧ m • P = 0}
  let p : S → division A.Points m := fun x =>
    ⟨i.proj.pts x.val,by change m • i.proj.pts x.val = 0; rw [← map_nsmul,x.property.2,map_zero]⟩
  have inj : Function.Injective p := by
    intro x y h
    apply Subtype.ext
    exact x.property.1.symm.trans ((congrArg i.inc.pts (congrArg Subtype.val h)).trans y.property.1)
  exact ⟨Set.finite_coe_iff.mp (Finite.of_injective p inj),
    (Nat.card_coe_set_eq S).symm.le.trans ((Nat.card_le_card_of_injective p inj).trans hcard.le)⟩

theorem extract (z : groundOrder Z) (hz : j.e * z * i.e = z)
    (onto : ∀ Q : Z.Points, j.e • Q = Q → ∃ P : Z.Points, i.e • P = P ∧ z • P = Q)
    (fin : {P : Z.Points | i.e • P = P ∧ z • P = 0}.Finite) :
    ∃ t : GroundMap A B, Function.Surjective t.pts ∧ Finite t.pts.ker ∧
      Nat.card t.pts.ker ≤ {P : Z.Points | i.e • P = P ∧ z • P = 0}.ncard := by
  obtain ⟨w,hw⟩ := z.property
  let t := j.proj.comp (w.comp i.inc)
  refine ⟨t,?_,?_⟩
  · intro y
    obtain ⟨x,hx,hxy⟩ := onto (j.inc.pts y) (congrArg j.inc.pts (j.split y))
    refine ⟨i.proj.pts x,?_⟩
    change j.proj.pts (w.pts (i.inc.pts (i.proj.pts x))) = y
    change i.inc.pts (i.proj.pts x) = x at hx
    change z.val x = j.inc.pts y at hxy
    rw [hx,hw]
    exact (congrArg j.proj.pts hxy).trans (j.split y)
  · let S := {P : Z.Points | i.e • P = P ∧ z • P = 0}
    let : Finite S := fin
    let p : t.pts.ker → S := fun x =>
      ⟨i.inc.pts x.val,congrArg i.inc.pts (i.split x.val),by
        have eq := congrArg (fun a : groundOrder Z => a.val (i.inc.pts x.val)) hz.symm
        change z.val (i.inc.pts x.val) =
          j.inc.pts (j.proj.pts (z.val (i.inc.pts (i.proj.pts (i.inc.pts x.val))))) at eq
        change z.val (i.inc.pts x.val) = 0
        have h : j.proj.pts (w.pts (i.inc.pts x.val)) = 0 := x.property
        rw [eq,i.split,← hw]
        exact (congrArg j.inc.pts h).trans (map_zero _)⟩
    have inj : Function.Injective p := by
      intro x y h
      apply Subtype.ext
      exact (i.split x.val).symm.trans ((congrArg i.proj.pts (congrArg Subtype.val h)).trans (i.split y.val))
    exact ⟨Finite.of_injective p inj,(Nat.card_le_card_of_injective p inj).trans (Nat.card_coe_set_eq S).le⟩

theorem bounded [NumberField K] (analytic : GeometricUniformisation)
    (milne : MilneKInverse K) {k g rankCap : ℕ}
    (D : Coordinates (1 : groundOrder Z) k) (hs : k ≤ rankCap)
    (catalog : (s : ℕ) → Finset (ProductTable s))
    (mem : regularCoefficients D ∈ catalog k)
    (nondeg : (tableTrace (regularCoefficients D)).det ≠ 0)
    (estimate : ∀ s, EuclideanVolumeEstimate k s)
    (hn : A.dim ≤ g) (f : GroundMap A B) (surj : Function.Surjective f.pts)
    [Finite f.pts.ker] (i : GroundFactor A Z) (j : GroundFactor B Z) :
    ∃ t : GroundMap A B, Function.Surjective t.pts ∧ Finite t.pts.ker ∧
      Nat.card t.pts.ker ≤ candidateBound rankCap g catalog := by
  obtain ⟨r,hr,hf⟩ := k_inverse_both K milne f surj
  obtain ⟨ι,u,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 Z
  obtain ⟨z,hz,onto,fin,hcard⟩ := candidate_degree i.idem j.idem D rankCap hs catalog mem
    nondeg estimate (i.embed j f) (j.embed i r) (Nat.card f.pts.ker) Nat.card_pos
    (i.corner j f) (i.inverse j f r _ hr) (j.corner i r) (j.inverse i r f _ hf)
    hn (i.projected analytic) (Z.divisible_of_uniformisation ι u)
  obtain ⟨t,ht,hfin,hsize⟩ := i.extract j z hz onto fin
  exact ⟨t,ht,hfin,hsize.trans hcard⟩


def lift : groundOrder A →+ groundOrder Z where
  toFun z := ⟨i.inc.pts.comp (z.val.comp i.proj.pts),by
    obtain ⟨w,hw⟩ := z.property
    exact ⟨i.inc.comp (w.comp i.proj),by rw [← hw]; rfl⟩⟩
  map_zero' := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    exact map_zero i.inc.pts
  map_add' u v := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    exact map_add i.inc.pts (u.val (i.proj.pts x)) (v.val (i.proj.pts x))

theorem catalog_cover {k rankCap : ℕ}
    (D : Coordinates (1 : groundOrder Z) k) (hs : k ≤ rankCap)
    (catalog : (s : ℕ) → Finset (ProductTable s))
    (mem : regularCoefficients D ∈ catalog k)
    (nondeg : (tableTrace (regularCoefficients D)).det ≠ 0)
    (estimate : ∀ s, EuclideanVolumeEstimate k s) (i : GroundFactor A Z) :
    ∃ n : ℕ, ∃ F : Coordinates (1 : groundOrder A) n,
      ⟨n,regularCoefficients F⟩ ∈ cornerCatalog rankCap catalog := by
  refine corner_catalog_cover i.idem D rankCap hs catalog mem nondeg estimate i.lift ?_ rfl ?_ ?_
  · intro x y
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro a
    change i.inc.pts (x.val (y.val (i.proj.pts a))) =
      i.inc.pts (x.val (i.proj.pts (i.inc.pts (y.val (i.proj.pts a)))))
    rw [i.split]
  · intro x y h
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro a
    have he := congrArg (fun u : groundOrder Z => i.proj.pts (u.val (i.inc.pts a))) h
    change i.proj.pts (i.inc.pts (x.val (i.proj.pts (i.inc.pts a)))) =
      i.proj.pts (i.inc.pts (y.val (i.proj.pts (i.inc.pts a)))) at he
    rwa [i.split,i.split,i.split] at he
  · intro z hz
    obtain ⟨w,hw⟩ := z.property
    refine ⟨⟨(i.proj.comp (w.comp i.inc)).pts,_,rfl⟩,?_⟩
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro a
    change i.inc.pts (i.proj.pts (w.pts (i.inc.pts (i.proj.pts a)))) = z.val a
    rw [hw]
    exact congrArg (fun u : groundOrder Z => u.val a) hz

end GroundFactor
end Q473Plus.Effect
