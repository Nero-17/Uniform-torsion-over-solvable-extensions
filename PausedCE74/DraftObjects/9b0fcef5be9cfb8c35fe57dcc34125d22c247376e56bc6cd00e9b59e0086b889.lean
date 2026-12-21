import Q473.DepthBridge.ProductGeometry

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.DepthBridge Q473.ModelBridge Q473.Main
noncomputable section

variable {K : Type} [Field K]

def geo40Equiv (A B F : AbelianVariety K)
    (π : Fin 4 → F.Points →+ A.Points) (δ : Fin 4 → F.Points →+ B.Points)
    (lift : ∀ a : Fin 4 → A.Points, ∀ b : Fin 4 → B.Points,
      ∃! x : F.Points, ∀ j, π j x = a j ∧ δ j x = b j) :
    F.Points ≃+ (Fin 4 → A.Points × B.Points) where
  toFun x j := (π j x, δ j x)
  invFun z := Classical.choose (lift (fun j => (z j).1) (fun j => (z j).2))
  left_inv x := by
    exact ((Classical.choose_spec (lift (fun j => π j x) (fun j => δ j x))).2
      x (fun _ => ⟨rfl, rfl⟩)).symm
  right_inv z := by
    funext j
    have hj := (Classical.choose_spec (lift (fun i => (z i).1) (fun i => (z i).2))).1 j
    exact Prod.ext hj.1 hj.2
  map_add' x y := by
    funext j
    exact Prod.ext (map_add (π j) x y) (map_add (δ j) x y)

theorem geo40Equiv_apply (A B F : AbelianVariety K)
    (π : Fin 4 → F.Points →+ A.Points) (δ : Fin 4 → F.Points →+ B.Points)
    (lift : ∀ a : Fin 4 → A.Points, ∀ b : Fin 4 → B.Points,
      ∃! x : F.Points, ∀ j, π j x = a j ∧ δ j x = b j)
    (x : F.Points) (j : Fin 4) :
    geo40Equiv A B F π δ lift x j = (π j x, δ j x) := rfl

variable {A B : AbelianVariety K} (P : BinaryProduct A B) (W : FinitePower P.variety 4)

def geo40Product : W.variety.Points ≃+ (Fin 4 → A.Points × B.Points) where
  toFun x j := P.points (W.points x j)
  invFun z := W.points.symm (fun j => P.points.symm (z j))
  left_inv x := by
    simp only [AddEquiv.symm_apply_apply]
  right_inv z := by
    funext j
    simp only [AddEquiv.apply_symm_apply]
  map_add' x y := by
    funext j
    simp only [map_add, Pi.add_apply]

theorem geo40Product_apply (x : W.variety.Points) (j : Fin 4) :
    geo40Product P W x j =
      (P.fst.pts ((W.proj j).pts x), P.snd.pts ((W.proj j).pts x)) := by
  rw [W.proj_apply, P.fst_apply, P.snd_apply]
  rfl

end
end Q473Plus.Effect.RankTables
