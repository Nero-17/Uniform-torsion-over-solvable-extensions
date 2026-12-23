import Mathlib
section PowerSource

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules
noncomputable section
namespace Q473.CE74.AffinePower
set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxSize 5500
universe u

section Clearing
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : R) (φ : M →ₗ[R] N) (A : Submodule R M)

def clearable : Submodule R N where
  carrier := {x | ∃ n : ℕ, ∃ y ∈ A, φ y = f ^ n • x}
  zero_mem' := ⟨0,0,A.zero_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨n,a,ha,ea⟩ ⟨m,b,hb,eb⟩
    refine ⟨n+m, f ^ m • a + f ^ n • b,
      A.add_mem (A.smul_mem _ ha) (A.smul_mem _ hb), ?_⟩
    rw [map_add, _root_.map_smul, _root_.map_smul, ea, eb, smul_add, ← mul_smul, ← mul_smul,
      ← pow_add, ← pow_add, Nat.add_comm m n]
  smul_mem' := by
    rintro r x ⟨n,a,ha,ea⟩
    exact ⟨n,r • a,A.smul_mem _ ha,by rw [_root_.map_smul, ea, smul_comm]⟩

theorem clear_restrict [IsLocalizedModule.Away f φ] (x : M)
    (h : φ x ∈ clearable f φ A) : ∃ n : ℕ, f ^ n • x ∈ A := by
  obtain ⟨n,y,hy,ey⟩ := h
  have hz : φ (f ^ n • x - y) = 0 := by rw [map_sub, _root_.map_smul, ey, sub_self]
  obtain ⟨⟨_,m,rfl⟩,hm⟩ := (IsLocalizedModule.eq_zero_iff (.powers f) φ).mp hz
  change f ^ m • (f ^ n • x - y) = 0 at hm
  rw [smul_sub, sub_eq_zero, ← mul_smul, ← pow_add] at hm
  refine ⟨m+n, ?_⟩
  rw [hm]
  exact A.smul_mem _ hy

end Clearing

variable {B X : Scheme.{u}} (i : B ⟶ X) (F : X.Modules) (j : ℕ)

def layer (U : X.affineOpens) : Submodule Γ(X,U.1) Γ(F,U.1) :=
  (i.ker.ideal U ^ j) • (⊤ : Submodule Γ(X,U.1) Γ(F,U.1))

def test (V : X.Opens) : Submodule Γ(X,V) Γ(F,V) where
  carrier := {x | ∀ (U : X.affineOpens) (h : U.1 ≤ V),
    F.presheaf.map (homOfLE h).op x ∈ layer i F j U}
  zero_mem' := by intro U h; rw [map_zero]; exact (layer i F j U).zero_mem
  add_mem' := by
    intro x y hx hy U h
    rw [map_add]
    exact (layer i F j U).add_mem (hx U h) (hy U h)
  smul_mem' := by
    intro r x hx U h
    rw [F.map_smul]
    exact (layer i F j U).smul_mem _ (hx U h)

theorem forward {V U : X.affineOpens} (h : V ≤ U) {x : Γ(F,U.1)}
    (hx : x ∈ layer i F j U) :
    F.presheaf.map (homOfLE h).op x ∈ layer i F j V := by
  refine Submodule.smul_induction_on
    (p := fun z => F.presheaf.map (homOfLE h).op z ∈ layer i F j V) hx ?_ ?_
  · intro r hr y _
    let a : V.1 ⟶ U.1 := homOfLE h
    have e := Ideal.mem_map_of_mem (X.presheaf.map a.op).hom hr
    rw [Ideal.map_pow, show Ideal.map (X.presheaf.map a.op).hom (i.ker.ideal U) =
      i.ker.ideal V from i.ker.map_ideal h] at e
    change F.presheaf.map a.op (r • y) ∈ layer i F j V
    erw [F.map_smul a r y]
    exact Submodule.smul_mem_smul e
      (show F.presheaf.map a.op y ∈ (⊤ : Submodule Γ(X,V.1) Γ(F,V.1)) from trivial)
  · intro a b ha hb
    rw [map_add]
    exact (layer i F j V).add_mem ha hb

variable {R : CommRingCat.{u}} (t : Spec R ⟶ X) [IsOpenImmersion t]
  (ht : IsAffineOpen (t ''ᵁ ⊤))

def topLayer : Submodule R Γ(F.restrict t, ⊤) where
  carrier := (layer i F j ⟨_,ht⟩ : Set Γ(F,t ''ᵁ ⊤))
  zero_mem' := (layer i F j ⟨_,ht⟩).zero_mem
  add_mem' := (layer i F j ⟨_,ht⟩).add_mem
  smul_mem' := by
    intro r x hx
    exact (layer i F j ⟨_,ht⟩).smul_mem
      ((t.appIso ⊤).inv (((Spec R).presheaf.map (homOfLE (le_top : (⊤ : (Spec R).Opens) ≤ ⊤)).op)
        ((Scheme.ΓSpecIso R).inv r))) hx

set_option maxHeartbeats 3200000 in
include ht in
theorem clearOnBasic [F.IsQuasicoherent] (f : R)
    (hv : IsAffineOpen (t ''ᵁ PrimeSpectrum.basicOpen f)) (y : Γ(F,t ''ᵁ ⊤))
    (hy : F.presheaf.map (homOfLE (t.image_mono (le_top : PrimeSpectrum.basicOpen f ≤ ⊤))).op y ∈
      layer i F j ⟨_,hv⟩) :
    ∃ n : ℕ, f ^ n • (show Γ(F.restrict t, ⊤) from y) ∈ topLayer i F j t ht := by
  let G := F.restrict t
  let D := PrimeSpectrum.basicOpen f
  let W : X.affineOpens := ⟨_,ht⟩
  let V : X.affineOpens := ⟨_,hv⟩
  let h : V ≤ W := t.image_mono (le_top : D ≤ ⊤)
  let a : V.1 ⟶ W.1 := homOfLE h
  let φ := ((modulesSpecToSheaf.obj G).obj.map (PrimeSpectrum.basicOpen f).leTop.op).hom
  have q : G.IsQuasicoherent := inferInstanceAs (((restrictFunctor t).obj F).IsQuasicoherent)
  letI loc : IsLocalizedModule.Away f φ :=
    (isIso_fromTildeΓ_iff_isLocalizing G).mp inferInstance f
  let A := topLayer i F j t ht
  let C := clearable f φ A
  let J : Ideal Γ(X,V.1) :=
    { carrier := {r | ∀ z : Γ(F,V.1), r • z ∈ C}
      zero_mem' := by intro z; rw [zero_smul]; exact C.zero_mem
      add_mem' := by
        intro r s hr hs z
        rw [add_smul]
        exact C.add_mem (hr z) (hs z)
      smul_mem' := by
        intro r s hs z
        rw [smul_eq_mul, mul_comm, mul_smul]
        exact hs (r • z) }
  have power : i.ker.ideal V ^ j ≤ J := by
    have eq : Ideal.map (X.presheaf.map a.op).hom (i.ker.ideal W) = i.ker.ideal V :=
      i.ker.map_ideal h
    rw [← eq, ← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro r hr
    change ∀ z : Γ(F,V.1), (X.presheaf.map a.op) r • z ∈ C
    intro z
    obtain ⟨n,w,hw⟩ := IsLocalizedModule.Away.surj (r := f) (f := φ) (y := (show Γ(G,D) from z))
    let u : Γ(F,W.1) := w
    let v : Γ(F,W.1) := r • u
    have hv' : v ∈ layer i F j W :=
      Submodule.smul_mem_smul hr (show u ∈ (⊤ : Submodule Γ(X,W.1) Γ(F,W.1)) from trivial)
    refine ⟨n,v,hv',?_⟩
    change F.presheaf.map a.op (r • u) = _
    have e : F.presheaf.map a.op u =
        (t.appIso D).inv (((Spec R).presheaf.map D.leTop.op)
          ((Scheme.ΓSpecIso R).inv (f ^ n))) • z := hw.symm
    erw [F.map_smul a r u, e, smul_comm] <;> rfl
  suffices hh : F.presheaf.map a.op y ∈ C from clear_restrict f φ A y hh
  refine Submodule.smul_induction_on
    (p := fun z : Γ(F,V.1) => z ∈ C) hy ?_ ?_
  · intro r hr z _
    have hz : ∀ w : Γ(F,V.1), r • w ∈ C := power hr
    exact hz z
  · intro x y hx hy'
    exact C.add_mem hx hy'

def locallyIn (U : X.affineOpens) (y : Γ(F,U.1)) : Prop :=
  ∀ x ∈ U.1, ∃ (V : X.Opens) (h : V ≤ U.1), x ∈ V ∧
    F.presheaf.map (homOfLE h).op y ∈ test i F j V

set_option maxHeartbeats 3200000 in
theorem descent [F.IsQuasicoherent] (U : X.affineOpens) :
    ∀ y : Γ(F,U.1), locallyIn i F j U y → y ∈ layer i F j U := by
  let R := Γ(X,U.1)
  let t := U.2.fromSpec
  have et : t ''ᵁ ⊤ = U.1 := t.image_top_eq_opensRange.trans U.2.opensRange_fromSpec
  let W : X.affineOpens := ⟨t ''ᵁ ⊤, by rw [et]; exact U.2⟩
  have ew : W = U := Subtype.ext et
  suffices ∀ y : Γ(F,W.1), locallyIn i F j W y → y ∈ layer i F j W by
    rw [ew] at this
    exact this
  intro y hy
  let G := F.restrict t
  let A := topLayer i F j t W.2
  let s : Set R := {f | ∃ h : X.basicOpen f ≤ W.1,
    F.presheaf.map (homOfLE h).op y ∈ layer i F j ⟨_, U.2.basicOpen f⟩}
  have hs : Ideal.span s = ⊤ := by
    apply U.2.self_le_iSup_basicOpen_iff.mp
    intro x hx
    have hxw : x ∈ W.1 := by rw [ew]; exact hx
    obtain ⟨V,hV,hxV,hM⟩ := hy x hxw
    obtain ⟨f,hf,hxf⟩ := U.2.exists_basicOpen_le ⟨x,hxV⟩ hx
    have hfs : f ∈ s := by
      refine ⟨hf.trans hV, ?_⟩
      have z := hM (⟨_,U.2.basicOpen f⟩ : X.affineOpens) hf
      exact (F.val.map_comp_apply (homOfLE hV).op (homOfLE hf).op y).symm ▸ z
    exact (le_iSup (fun g : s => X.basicOpen g.val) ⟨f,hfs⟩) hxf
  change y ∈ A
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem A s hs y ?_
  rintro ⟨f,hf⟩
  obtain ⟨h,hyf⟩ := hf
  have ev : t ''ᵁ PrimeSpectrum.basicOpen f = X.basicOpen f := U.2.fromSpec_image_basicOpen f
  have hv : IsAffineOpen (t ''ᵁ PrimeSpectrum.basicOpen f) := by
    rw [ev]
    exact U.2.basicOpen f
  apply clearOnBasic i F j t W.2 f hv y
  let V : X.affineOpens := ⟨_,hv⟩
  have eV : V = ⟨_,U.2.basicOpen f⟩ := Subtype.ext ev
  have hV : ∀ Z : X.affineOpens, Z = ⟨_,U.2.basicOpen f⟩ →
      ∀ hz : Z.1 ≤ W.1, F.presheaf.map (homOfLE hz).op y ∈ layer i F j Z := by
    rintro _ rfl _
    exact hyf
  exact hV V eV _

def bounds : Set F.Submodule :=
  {N | ∀ U : X.affineOpens, layer i F j U ≤ N.obj (op U.1)}

def generated := sInf (bounds i F j)

def candidate [F.IsQuasicoherent] : F.Submodule where
  obj V := test i F j V.unop
  map := by
    intro V W f x hx
    change F.val.map f x ∈ test i F j W.unop
    intro U h
    have e := F.val.map_comp_apply f (homOfLE h).op x
    change F.val.map (homOfLE h).op (F.val.map f x) ∈ layer i F j U
    erw [← e]
    exact hx U (h.trans f.unop.le)
  isSheaf := by
    intro V x hx U h
    apply descent i F j U
    intro p hp
    obtain ⟨W,g,hg,hpW⟩ := hx p (h hp)
    refine ⟨W ⊓ U.1, inf_le_right, ⟨hpW,hp⟩, ?_⟩
    intro Z hz
    have a := (show F.val.map g.op x ∈ test i F j W from hg) Z (hz.trans inf_le_left)
    have e := F.val.map_comp_apply g.op (homOfLE (hz.trans inf_le_left)).op x
    have b := F.val.map_comp_apply (homOfLE h).op (homOfLE (inf_le_right : W ⊓ U.1 ≤ U.1)).op x
    have c := F.val.map_comp_apply
      ((homOfLE h).op ≫ (homOfLE (inf_le_right : W ⊓ U.1 ≤ U.1)).op) (homOfLE hz).op x
    have eq : F.presheaf.map (homOfLE hz).op
        (F.presheaf.map (homOfLE (inf_le_right : W ⊓ U.1 ≤ U.1)).op
          (F.presheaf.map (homOfLE h).op x)) =
        F.presheaf.map (homOfLE (hz.trans inf_le_left)).op (F.val.map g.op x) :=
      (congrArg (fun y => F.val.map (homOfLE hz).op y) b.symm).trans (c.symm.trans e)
    rw [eq]
    exact a

theorem reverse [F.IsQuasicoherent] (U : X.affineOpens) :
    (generated i F j).obj (op U.1) ≤ layer i F j U := by
  have hb : candidate i F j ∈ bounds i F j := by
    intro V x hx W h
    exact forward i F j (V := W) (U := V) h hx
  have le : generated i F j ≤ candidate i F j := sInf_le hb
  intro x hx
  have hn : x ∈ test i F j U.1 := (SheafOfModules.Submodule.le_iff.mp le) (op U.1) hx
  have e := hn U le_rfl
  change F.presheaf.map (𝟙 (op U.1)) x ∈ layer i F j U at e
  simpa using e

end Q473.CE74.AffinePower
end
end PowerSource
section ChartSource

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules

namespace Q473.CE74.AffineQuotientChart
noncomputable section
universe u
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

section Affine
variable {R : CommRingCat.{u}} {M N : ModuleCat.{u} R} (a : M ⟶ N)

abbrev quo : ModuleCat R := ModuleCat.of R (N ⧸ LinearMap.range a.hom)
abbrev π : N ⟶ quo a := ModuleCat.ofHom (LinearMap.range a.hom).mkQ

def sheafIso : tilde (quo a) ≅ cokernel ((tilde.functor R).map a) :=
  (CokernelCofork.mapIsColimit _ (ModuleCat.cokernelIsColimit a)
    (tilde.functor R)).coconePointUniqueUpToIso (colimit.isColimit _)

theorem sheafIso_π :
    (tilde.functor R).map (π a) ≫ (sheafIso a).hom =
      cokernel.π ((tilde.functor R).map a) := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (CokernelCofork.mapIsColimit _ (ModuleCat.cokernelIsColimit a)
      (tilde.functor R)) (colimit.isColimit _) WalkingParallelPair.one

abbrev sections := moduleSpecΓFunctor.obj (cokernel ((tilde.functor R).map a))

def compare : quo a ≅ sections a :=
  (tilde.toTildeΓNatIso (R := R)).app (quo a) ≪≫ moduleSpecΓFunctor.mapIso (sheafIso a)

def project : N ⟶ sections a :=
  (tilde.toTildeΓNatIso (R := R)).hom.app N ≫
    moduleSpecΓFunctor.map (cokernel.π ((tilde.functor R).map a))

theorem representative : π a ≫ (compare a).hom = project a := by
  change π a ≫ (tilde.toTildeΓNatIso (R := R)).hom.app (quo a) ≫
      moduleSpecΓFunctor.map (sheafIso a).hom = _
  rw [← Category.assoc]
  have h : π a ≫ (tilde.toTildeΓNatIso (R := R)).hom.app (quo a) =
      (tilde.toTildeΓNatIso (R := R)).hom.app N ≫
        moduleSpecΓFunctor.map ((tilde.functor R).map (π a)) :=
    (tilde.toTildeΓNatIso (R := R)).hom.naturality (π a)
  rw [h, Category.assoc, ← Functor.map_comp, sheafIso_π]
  rfl

theorem criterion (x y : N) :
    project a x = project a y ↔ x - y ∈ LinearMap.range a.hom := by
  rw [← representative]
  change (compare a).hom (π a x) = (compare a).hom (π a y) ↔ _
  rw [(ConcreteCategory.bijective_of_isIso (compare a).hom).injective.eq_iff]
  exact Submodule.Quotient.eq _

theorem onto : Function.Surjective (project a) := by
  rw [← representative]
  exact (ConcreteCategory.bijective_of_isIso (compare a).hom).surjective.comp
    (Submodule.mkQ_surjective _)

end Affine

variable {X B : Scheme.{u}} (i : B ⟶ X) (F : X.Modules) (j : ℕ)
    {U V : X.affineOpens}

abbrev layer (U : X.affineOpens) : Submodule Γ(X,U) Γ(F,U) :=
  (i.ker.ideal U) ^ j • (⊤ : Submodule Γ(X,U) Γ(F,U))

def adjacent (U : X.affineOpens) :
    ModuleCat.of Γ(X,U) (layer i F (j+1) U) ⟶ ModuleCat.of Γ(X,U) (layer i F j U) :=
  ModuleCat.ofHom (Submodule.inclusion (show layer i F (j+1) U ≤ layer i F j U from
    Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ j))))

abbrev chartIso (U : X.affineOpens) := compare (adjacent i F j U)

theorem restrict_mem (h : V ≤ U) (x : Γ(F,U)) (hx : x ∈ layer i F j U) :
    F.presheaf.map (homOfLE h).op x ∈ layer i F j V := by
  refine Submodule.smul_induction_on
    (p := fun z : Γ(F,U.1) => F.presheaf.map (homOfLE h).op z ∈ layer i F j V) hx ?_ ?_
  · intro r hr z _
    let a : V.1 ⟶ U.1 := homOfLE h
    have e := Ideal.mem_map_of_mem (X.presheaf.map a.op).hom hr
    rw [Ideal.map_pow, show Ideal.map (X.presheaf.map a.op).hom (i.ker.ideal U) =
      i.ker.ideal V from i.ker.map_ideal h] at e
    change F.presheaf.map a.op (r • z) ∈ layer i F j V
    erw [F.map_smul]
    exact Submodule.smul_mem_smul e
      (show F.presheaf.map a.op z ∈ (⊤ : Submodule Γ(X,V.1) Γ(F,V.1)) from trivial)
  · intro x y hx hy
    rw [map_add]
    exact (layer i F j V).add_mem hx hy

def res (h : V ≤ U) (x : layer i F j U) : layer i F j V :=
  ⟨_, restrict_mem i F j h x x.property⟩

theorem eq_iff (x y : layer i F j U) :
    project (adjacent i F j U) x = project (adjacent i F j U) y ↔
      x.val - y.val ∈ layer i F (j+1) U := by
  rw [criterion]
  constructor
  · rintro ⟨z, hz⟩
    have he : z.val = x.val - y.val := congrArg Subtype.val hz
    exact he ▸ z.property
  · intro h
    exact ⟨⟨_, h⟩, Subtype.ext rfl⟩

def sectionRes (h : V ≤ U) (s : sections (adjacent i F j U)) :
    sections (adjacent i F j V) :=
  project (adjacent i F j V) (res i F j h ((onto (adjacent i F j U) s).choose))

theorem restriction_square (h : V ≤ U) (x : layer i F j U) :
    sectionRes i F j h (project (adjacent i F j U) x) =
      project (adjacent i F j V) (res i F j h x) := by
  unfold sectionRes
  apply (eq_iff i F j _ _).mpr
  have he := (onto (adjacent i F j U) (project (adjacent i F j U) x)).choose_spec
  have hm := (eq_iff i F j _ _).mp he
  have hy := restrict_mem i F (j+1) h _ hm
  rw [map_sub] at hy
  exact hy

end
end Q473.CE74.AffineQuotientChart
end ChartSource

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules

namespace Q473.CE74.GeneratedKernel
open AffineQuotientChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 5500
set_option maxHeartbeats 3000000
universe u
variable {B X : Scheme.{u}} (i : B ⟶ X) (F : X.Modules) (j : ℕ)
    (O : X.Opens)

abbrev term := (AffinePower.generated i F j).obj (op O)

theorem basic (U : X.affineOpens) :
    layer i F j U ≤ term i F j U.1 := by
  intro x hx
  unfold term AffinePower.generated
  simp only [SheafOfModules.Submodule.toSubmodule_sInf,
    PresheafOfModules.Submodule.sInf_obj, Submodule.mem_iInf]
  rintro _ ⟨N, hn, rfl⟩
  exact hn U hx

theorem step : term i F (j+1) O ≤ term i F j O := by
  have h : AffinePower.generated i F (j+1) ≤ AffinePower.generated i F j := by
    unfold AffinePower.generated
    apply sInf_le
    intro U
    exact le_trans (show layer i F (j+1) U ≤ layer i F j U from
      Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ j))) (basic i F j U)
  exact (SheafOfModules.Submodule.le_iff.mp h) (op O)

def inclusion : term i F (j+1) O →+ term i F j O :=
  (Submodule.inclusion (step i F j O)).toAddMonoidHom

abbrev Families := ∀ U : {U : X.affineOpens // U.1 ≤ O}, ↥(sections (adjacent i F j U.val))

def restrictAdd {U V : X.affineOpens} (h : V ≤ U) :
    layer i F j U →+ layer i F j V where
  toFun := res i F j h
  map_zero' := by
    apply Subtype.ext
    change F.presheaf.map (homOfLE (show V.1 ≤ U.1 from h)).op (0 : Γ(F,U.1)) = 0
    rw [map_zero]
  map_add' x y := by
    apply Subtype.ext
    let f : V.1 ⟶ U.1 := homOfLE h
    change F.presheaf.map f.op (x.val + y.val) =
      F.presheaf.map f.op x.val + F.presheaf.map f.op y.val
    rw [map_add]

def q (U : X.affineOpens) : layer i F j U →+ sections (adjacent i F j U) :=
  (project (adjacent i F j U)).hom.toAddMonoidHom

def transition {U V : X.affineOpens} (h : V ≤ U) :
    sections (adjacent i F j U) →+ sections (adjacent i F j V) where
  toFun := sectionRes i F j h
  map_zero' := by
    have e : sectionRes i F j h (q i F j U 0) =
        q i F j V (restrictAdd i F j h 0) := restriction_square i F j h (0 : layer i F j U)
    rw [map_zero, map_zero, map_zero] at e
    exact e
  map_add' s t := by
    obtain ⟨x, rfl⟩ := onto (adjacent i F j U) s
    obtain ⟨y, rfl⟩ := onto (adjacent i F j U) t
    change sectionRes i F j h (q i F j U x + q i F j U y) =
      sectionRes i F j h (q i F j U x) + sectionRes i F j h (q i F j U y)
    have sq (z : layer i F j U) : sectionRes i F j h (q i F j U z) =
        q i F j V (restrictAdd i F j h z) := restriction_square i F j h z
    rw [← map_add, sq, sq, sq, map_add, map_add]

def compatible : AddSubgroup (Families i F j O) where
  carrier := {s | ∀ (U V : X.affineOpens) (hu : U.1 ≤ O) (h : V ≤ U),
    transition i F j h (s ⟨U, hu⟩) = s ⟨V, le_trans (show V.1 ≤ U.1 from h) hu⟩}
  zero_mem' := by intro U V hu h; exact map_zero (transition i F j h)
  add_mem' := by
    intro s t hs ht U V hu h
    exact (map_add (transition i F j h) (s ⟨U, hu⟩) (t ⟨U, hu⟩)).trans
      (congrArg₂ (· + ·) (hs U V hu h) (ht U V hu h))
  neg_mem' := by
    intro s hs U V hu h
    exact (map_neg (transition i F j h) (s ⟨U, hu⟩)).trans
      (congrArg Neg.neg (hs U V hu h))

variable [F.IsQuasicoherent]

theorem affine_eq (U : X.affineOpens) :
    term i F j U.1 = layer i F j U :=
  le_antisymm (AffinePower.reverse i F j U) (basic i F j U)

def localize (U : X.affineOpens) (h : U.1 ≤ O) :
    term i F j O →+ layer i F j U where
  toFun x := ⟨F.presheaf.map (homOfLE h).op x.val,
    AffinePower.reverse i F j U ((AffinePower.generated i F j).map
      (homOfLE h).op x.property)⟩
  map_zero' := by
    apply Subtype.ext
    change F.presheaf.map (homOfLE (show U.1 ≤ O from h)).op (0 : Γ(F,O)) = 0
    rw [map_zero]
  map_add' x y := by
    apply Subtype.ext
    let f : U.1 ⟶ O := homOfLE h
    change F.presheaf.map f.op (x.val + y.val) =
      F.presheaf.map f.op x.val + F.presheaf.map f.op y.val
    rw [map_add]

def projection : term i F j O →+ compatible i F j O where
  toFun x := ⟨fun a => q i F j a.val (localize i F j O a.val a.property x), by
    intro U V hu h
    have e : res i F j h (localize i F j O U hu x) =
        localize i F j O V (le_trans (show V.1 ≤ U.1 from h) hu) x := by
      apply Subtype.ext
      exact (F.val.map_comp_apply (homOfLE hu).op (homOfLE (show V.1 ≤ U.1 from h)).op x.val).symm
    exact (restriction_square i F j h (localize i F j O U hu x)).trans
      (congrArg (q i F j V) e)⟩
  map_zero' := by
    apply Subtype.ext
    funext a
    obtain ⟨U, h⟩ := a
    exact map_zero ((q i F j U).comp (localize i F j O U h))
  map_add' x y := by
    apply Subtype.ext
    funext a
    obtain ⟨U, h⟩ := a
    exact map_add ((q i F j U).comp (localize i F j O U h)) x y

theorem vanish (U : X.affineOpens) (x : layer i F j U) :
    q i F j U x = 0 ↔ x.val ∈ layer i F (j+1) U := by
  have e : q i F j U x = q i F j U 0 ↔
      x.val - (0 : layer i F j U).val ∈ layer i F (j+1) U :=
    AffineQuotientChart.eq_iff i F j x 0
  rw [map_zero, Submodule.coe_zero, sub_zero] at e
  exact e

theorem kernel :
    (projection i F j O).ker = (inclusion i F j O).range := by
  ext x
  constructor
  · intro hx
    change projection i F j O x = 0 at hx
    have hm : x.val ∈ term i F (j+1) O := by
      apply (AffinePower.generated i F (j+1)).isSheaf
      intro p hp
      obtain ⟨W, hw, hpw, hwO⟩ := exists_isAffineOpen_mem_and_subset (U := O) hp
      let U : X.affineOpens := ⟨W, hw⟩
      have h : U.1 ≤ O := hwO
      have he : q i F j U (localize i F j O U h x) = 0 :=
        congrArg (fun s : compatible i F j O => s.val ⟨U, h⟩) hx
      exact ⟨W, homOfLE h, basic i F (j+1) U ((vanish i F j U _).mp he), hpw⟩
    exact ⟨⟨x.val, hm⟩, Subtype.ext rfl⟩
  · rintro ⟨y, rfl⟩
    change projection i F j O (inclusion i F j O y) = 0
    apply Subtype.ext
    funext a
    obtain ⟨U, h⟩ := a
    exact (vanish i F j U (localize i F j O U h (inclusion i F j O y))).mpr
      (localize i F (j+1) O U h y).property

end
end Q473.CE74.GeneratedKernel
