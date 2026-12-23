import Mathlib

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
