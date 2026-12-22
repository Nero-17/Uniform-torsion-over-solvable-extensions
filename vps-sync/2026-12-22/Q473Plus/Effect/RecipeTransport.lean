import Q473Plus.Effect.FibreHeight
namespace Q473Plus.Effect.Payload
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem poly_transport (α : K) (xs : List K) (p : Poly) :
    eval (algebraMap K L α) (xs.map (algebraMap K L)) p =
      algebraMap K L (eval α xs p) := by
  exact (evaluateRing_map α xs p (Algebra.ofId K L)).symm

theorem patch_transport (α : K) (xs : List K) (q : EqPatch) (hx : holds q α xs) :
    holds q (algebraMap K L α) (xs.map (algebraMap K L)) := by
  refine ⟨(List.length_map _).trans hx.1,fun p hp => ?_⟩
  rw [poly_transport,hx.2 p hp,map_zero]

theorem recipe_transport (α : K) (xs zs : List K) (p : Recipe) (hz : zs ∈ recipeEval α xs p) :
    zs.map (algebraMap K L) ∈ recipeEval (algebraMap K L α) (xs.map (algebraMap K L)) p := by
  obtain ⟨c,hc,ys,hl,he,hn,rfl⟩ := hz
  refine ⟨c,hc,ys.map (algebraMap K L),(List.length_map _).trans hl,?_,?_,?_⟩
  · intro q hq
    rw [← List.map_append,poly_transport,he q hq,map_zero]
  · intro q hq
    rw [← List.map_append,poly_transport]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr (hn q hq)
  · rw [← List.map_append,List.map_map]
    apply List.map_congr_left
    intro q _
    exact (poly_transport α _ q).symm

variable [NumberField K] [CharZero L] [Algebra.IsAlgebraic ℚ L]

theorem coord_map (ext : NormalizedExtension) (x : List K) :
    coordHeight (x.map (algebraMap K L)) = listHeight x / Module.finrank ℚ K := by
  have eq : x.map (algebraMap K L) = List.ofFn (fun i => algebraMap K L (x.get i)) := by
    change _ = List.ofFn ((algebraMap K L) ∘ x.get)
    rw [← List.map_ofFn];simp
  rw [eq,coord_ofFn ext,absolute_map ext]
  rfl

theorem chosen_height (ext : NormalizedExtension) {V : Type} [AddCommGroup V] [Module L V]
    {n : ℕ} (s : Fin n → V) (x : List K)
    (hx : x.map (algebraMap K L) ∈ fibreLists (L := L) s) :
    coordHeight (Classical.epsilon (· ∈ fibreLists (L := L) s)) =
      listHeight x / Module.finrank ℚ K := by
  exact (fibre_height ext s _ _ (Classical.epsilon_spec ⟨_,hx⟩) hx).trans (coord_map ext x)
end Q473Plus.Effect.Payload
