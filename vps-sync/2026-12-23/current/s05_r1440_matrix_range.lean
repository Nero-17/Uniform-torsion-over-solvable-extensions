import s05_r1440_integral_image
import s05_r1440_sat_double
import s05_kernel_pair_b

noncomputable section
namespace Q473.CE74.Minor1440
open SatReduce

variable {D E V W : Type*} [AddCommGroup D] [AddCommGroup E]
    [AddCommGroup V] [AddCommGroup W] {n m : ℕ}

def sameKernel (f : D →+ V) (g : D →+ W) (h : f.ker = g.ker) :
    f.range ≃+ g.range := by
  let e : (D ⧸ f.ker) ≃+ (D ⧸ g.ker) := by
    rw [h]
  exact (QuotientAddGroup.quotientKerEquivRange f).symm.trans
    (e.trans (QuotientAddGroup.quotientKerEquivRange g))

def coords (c : Module.Basis (Fin m) ℤ (E × E)) (f : D →ₗ[ℤ] E × E)
    (t : ℕ) : D →+ (Fin m → ZMod t) where
  toFun x i := (c.equivFun (f x) i : ZMod t)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

theorem coords_zero (c : Module.Basis (Fin m) ℤ (E × E)) (f : D →ₗ[ℤ] E × E)
    (t : ℕ) (x : D) :
    coords c f t x = 0 ↔ ∃ y : E × E, (t : ℤ) • y = f x := by
  constructor
  · intro hx
    have hd (i : Fin m) : (t : ℤ) ∣ c.equivFun (f x) i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ t).mp (congrFun hx i)
    choose z hz using hd
    refine ⟨c.equivFun.symm z, c.equivFun.injective ?_⟩
    rw [map_smul, c.equivFun.apply_symm_apply]
    funext i
    simpa only [Pi.smul_apply, zsmul_eq_mul, Int.cast_id] using (hz i).symm
  · rintro ⟨y, hy⟩
    funext i
    change (c.equivFun (f x) i : ZMod t) = 0
    rw [← hy, map_smul]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ t).mpr
    exact ⟨c.equivFun y i, by simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_id]⟩

def actual (f : D →ₗ[ℤ] E × E) (p : ℕ) :
    D →+ ((E ⧸ multiples E p) × (E ⧸ multiples E p)) :=
  (((multiples E p).mkQ.prodMap (multiples E p).mkQ).comp f).toAddMonoidHom

def actualSq (f : D →ₗ[ℤ] E × E) (p : ℕ) :
    D →+ ((E × E) ⧸ (KernelPairB.scale (E := E × E) p).range) :=
  (QuotientAddGroup.mk' _).comp f.toAddMonoidHom

theorem actual_kernel (c : Module.Basis (Fin m) ℤ (E × E))
    (f : D →ₗ[ℤ] E × E) (p : ℕ) :
    (actual f p).ker = (coords c f p).ker := by
  ext x
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, coords_zero]
  have hz (z : E) : (multiples E p).mkQ z = 0 ↔ ∃ a : E, (p : ℤ) • a = z := by
    change z ∈ LinearMap.ker (multiples E p).mkQ ↔ _
    rw [Submodule.ker_mkQ]
    rfl
  change ((multiples E p).mkQ (f x).1, (multiples E p).mkQ (f x).2) = (0,0) ↔ _
  rw [Prod.mk.injEq, hz, hz]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨(a,b), Prod.ext ha hb⟩
  · rintro ⟨y, hy⟩
    exact ⟨⟨y.1, congrArg Prod.fst hy⟩, ⟨y.2, congrArg Prod.snd hy⟩⟩

theorem actualSq_kernel (c : Module.Basis (Fin m) ℤ (E × E))
    (f : D →ₗ[ℤ] E × E) (p : ℕ) :
    (actualSq f p).ker = (coords c f (p^2)).ker := by
  ext x
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, coords_zero]
  change QuotientAddGroup.mk (f x) =
    (0 : (E × E) ⧸ (KernelPairB.scale (E := E × E) p).range) ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  change (∃ y : E × E, (p^2 : ℕ) • y = f x) ↔ _
  simp only [natCast_zsmul]

theorem matrix_coords (b : Module.Basis (Fin n) ℤ D)
    (c : Module.Basis (Fin m) ℤ (E × E)) (f : D →ₗ[ℤ] E × E) (t : ℕ) :
    Set.range (coords c f t) = Set.range (fun z : Fin n → ℤ =>
      fun i => ((LinearMap.toMatrix b c f).mulVec z i : ZMod t)) := by
  have comm (x : D) : (LinearMap.toMatrix b c f).mulVec (b.equivFun x) =
      c.equivFun (f x) := by
    rw [b.equivFun_apply, c.equivFun_apply]
    exact LinearMap.toMatrix_mulVec_repr b c f x
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨b.equivFun x, ?_⟩
    exact congrArg (fun v : Fin m → ℤ => fun i => (v i : ZMod t)) (comm x)
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := b.equivFun.surjective z
    refine ⟨x, ?_⟩
    exact congrArg (fun v : Fin m → ℤ => fun i => (v i : ZMod t)) (comm x).symm

theorem span_rank (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] [Module (ZMod p) W]
    (a : D →+ V) (g : D →+ W) (hk : a.ker = g.ker)
    (U : Submodule (ZMod p) W) (hu : Set.range g = (U : Set W)) :
    Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range a)) =
      Module.finrank (ZMod p) U := by
  let S := AddSubgroup.toZModSubmodule p a.range
  let T := AddSubgroup.toZModSubmodule p g.range
  have hs : Submodule.span (ZMod p) (Set.range a) = S :=
    Submodule.span_eq S
  have ht : T = U := SetLike.coe_injective hu
  rw [hs, ← ht]
  let e := sameKernel a g hk
  let l : S →ₗ[ZMod p] T := AddMonoidHom.toZModLinearMap p
    (show S →+ T from e.toAddMonoidHom)
  exact (LinearEquiv.ofBijective l e.bijective).finrank_eq

theorem matrix_range (p : ℕ) [Fact p.Prime] (b : Module.Basis (Fin n) ℤ D)
    (c : Module.Basis (Fin m) ℤ (E × E)) (f : D →ₗ[ℤ] E × E) :
    let A := LinearMap.toMatrix b c f
    let r := Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range (actual f p)))
    let I := Set.range (actualSq f p)
    r = (A.map (fun z => (z : ZMod p))).rank ∧
      p ^ (2*r) ≤ Nat.card I ∧ ∃ k : ℕ, Nat.card I = p^k := by
  intro A r I
  let L := (A.map (fun z => (z : ZMod p))).mulVecLin
  have hr : r = (A.map (fun z => (z : ZMod p))).rank := by
    apply span_rank p (actual f p) (coords c f p) (actual_kernel c f p) (LinearMap.range L)
    rw [matrix_coords b c f]
    have comm (z : Fin n → ℤ) :
        L (fun j => (z j : ZMod p)) = fun i => (A.mulVec z i : ZMod p) := by
      funext i
      change (A.map (fun z => (z : ZMod p))).mulVec (fun j => (z j : ZMod p)) i = _
      simp [Matrix.mulVec, dotProduct]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, comm z⟩
    · rintro ⟨u, rfl⟩
      choose z hz using fun j => ZMod.intCast_surjective (u j)
      exact ⟨z, (comm z).symm.trans (congrArg L (funext hz))⟩
  have hc : Nat.card I = Nat.card (Set.range (coords c f (p^2))) :=
    Nat.card_congr (sameKernel _ _ (actualSq_kernel c f p)).toEquiv
  refine ⟨hr, ?_⟩
  rw [hc, matrix_coords b c f]
  exact (integral_image (p := p) A hr.le).2

end Q473.CE74.Minor1440
