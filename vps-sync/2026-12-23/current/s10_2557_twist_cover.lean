import Mathlib

open AlgebraicGeometry CategoryTheory
namespace Q473.CE74.Frames
noncomputable section
universe u
variable {B : Scheme.{u}} {M N : B.Modules} {U V : B.Opens}

structure Frame (M : B.Modules) (U : B.Opens) where
  basis : ∀ V : B.Opens, V ≤ U → Γ(B, V) ≃ₗ[Γ(B, V)] Γ(M, V)
  natural : ∀ {V W : B.Opens} (h : V ≤ U) (k : W ≤ V) (r : Γ(B,V)),
    M.presheaf.map (homOfLE k).op (basis V h r) =
      basis W (k.trans h) (B.presheaf.map (homOfLE k).op r)

def Frame.restrict (t : Frame M U) (h : V ≤ U) : Frame M V where
  basis W k := t.basis W (k.trans h)
  natural k l r := t.natural (k.trans h) l r

def atOpen (e : M ≅ N) (W : B.Opens) :
    Γ(M,W) ≃ₗ[Γ(B,W)] Γ(N,W) where
  toFun := e.hom.app W
  invFun := e.inv.app W
  left_inv x := by
    have h := congrArg (fun f : M ⟶ M => f.app W) e.hom_inv_id
    exact ConcreteCategory.congr_hom h x
  right_inv x := by
    have h := congrArg (fun f : N ⟶ N => f.app W) e.inv_hom_id
    exact ConcreteCategory.congr_hom h x
  map_add' x y := map_add (e.hom.app W).hom x y
  map_smul' r x := e.hom.app_smul r x

def Frame.transport (t : Frame M U) (e : M ≅ N) : Frame N U where
  basis W h := (t.basis W h).trans (atOpen e W)
  natural := by
    intro V W h k r
    change N.presheaf.map (homOfLE k).op (e.hom.app V (t.basis V h r)) =
      e.hom.app W (t.basis W (k.trans h) (B.presheaf.map (homOfLE k).op r))
    rw [← t.natural h k r]
    exact (ConcreteCategory.congr_hom (e.hom.mapPresheaf.naturality (homOfLE k).op)
      (t.basis V h r)).symm

def transition (s t : Frame M U) : Γ(B,U)ˣ :=
  let f := (s.basis U le_rfl).trans (t.basis U le_rfl).symm
  { val := f 1
    inv := f.symm 1
    val_inv := by
      calc
        _ = f.symm (f 1 • (1 : Γ(B,U))) := (f.symm.map_smul (f 1) 1).symm
        _ = 1 := by simp
    inv_val := by
      calc
        _ = f (f.symm 1 • (1 : Γ(B,U))) := (f.map_smul (f.symm 1) 1).symm
        _ = 1 := by simp }

theorem transition_spec (s t : Frame M U) :
    t.basis U le_rfl (transition s t : Γ(B,U)) = s.basis U le_rfl 1 :=
  (t.basis U le_rfl).apply_symm_apply _

theorem transition_transport (s t : Frame M U) (e : M ≅ N) :
    transition (s.transport e) (t.transport e) = transition s t := by
  apply Units.ext
  apply ((t.transport e).basis U le_rfl).injective
  rw [transition_spec]
  exact congrArg (atOpen e U) (transition_spec s t).symm

def InvertibleOnCover (M : B.Modules) : Prop :=
  ∀ x : B, ∃ U : B.Opens, x ∈ U ∧ Nonempty (Frame M U)

theorem simultaneous {X Y : Scheme.{u}} (i : B ⟶ X) (g : X ⟶ Y)
    (F I : X.Modules) (E : Y.Modules)
    (iso : (Scheme.Modules.pullback i).obj I ≅ (Scheme.Modules.pullback (i ≫ g)).obj E)
    (hf : InvertibleOnCover ((Scheme.Modules.pullback i).obj F))
    (hi : InvertibleOnCover ((Scheme.Modules.pullback i).obj I))
    {J : Type*} (cover : J → B.Opens) (hc : ∀ x : B, ∃ j, x ∈ cover j) :
    ∀ x : B, ∃ (j : J) (W : B.Opens), x ∈ W ∧ W ≤ cover j ∧
      Nonempty (Frame ((Scheme.Modules.pullback i).obj F) W) ∧
      ∃ (t : Frame ((Scheme.Modules.pullback i).obj I) W)
        (s : Frame ((Scheme.Modules.pullback (i ≫ g)).obj E) W),
        ∀ (V : B.Opens) (h : V ≤ W) (r : Γ(B,V)),
          s.basis V h r = iso.hom.app V (t.basis V h r) := by
  intro x
  obtain ⟨j, hj⟩ := hc x
  obtain ⟨U, hu, ⟨a⟩⟩ := hf x
  obtain ⟨V, hv, ⟨b⟩⟩ := hi x
  let W := cover j ⊓ (U ⊓ V)
  have hU : W ≤ U := le_trans inf_le_right inf_le_left
  have hV : W ≤ V := le_trans inf_le_right inf_le_right
  exact ⟨j, W, ⟨hj, hu, hv⟩, inf_le_left, ⟨a.restrict hU⟩,
    b.restrict hV, (b.restrict hV).transport iso, fun _ _ _ => rfl⟩

end
end Q473.CE74.Frames
#print axioms Q473.CE74.Frames.simultaneous
#print axioms Q473.CE74.Frames.transition_transport
