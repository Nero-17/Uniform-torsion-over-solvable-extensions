import TateNative97Degree
namespace Q473Plus.Cad.Fiber7
theorem intersectionIndex981 {G B : Type} [Group G] [Group B] [Finite B]
    (q : G →* B) (H J : Subgroup G) (hk : q.ker = H) :
    (H.comap J.subtype).index ≤ Nat.card B := by
  let r := q.comp J.subtype
  have he : H.comap J.subtype = r.ker := by rw [← hk]; rfl
  rw [he]
  change Nat.card (J ⧸ r.ker) ≤ Nat.card B
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange r).toEquiv]
  exact Nat.card_le_card_of_injective (fun x : r.range => x.val) Subtype.val_injective
end Q473Plus.Cad.Fiber7
