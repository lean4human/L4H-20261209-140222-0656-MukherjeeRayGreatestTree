-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction

open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree (Black IsZeroForcing)
open D5.S3.Combinatorics.Graph.ZeroForcing
open D5.S3.Combinatorics.Graph.ZeroForcing.ConnectedForcingCrossingRefutation
  (coefficient connectedForcing)

private theorem mukherjeeRayGreatestTreeIsZeroForcing_iff {V : Type*}
    (G : SimpleGraph V) (S : Set V) :
    mukherjeeRayGreatestTreeIsZeroForcing G S ↔ IsZeroForcing G S := by
  constructor
  · intro h v
    refine h {x | Black G S x} ?_ ?_ v
    · intro x hx
      change Black G S x
      constructor
      exact hx
    · intro u w hu huw hrest
      exact Black.force hu huw hrest
  · intro h B hS hstep v
    have hv : Black G S v := h v
    induction hv
    case force hu huw hrest ihu ihrest =>
      exact hstep _ _ ihu huw ihrest
    rename_i hseed
    exact hS hseed

private theorem mukherjeeRayGreatestTreeCoefficient_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    mukherjeeRayGreatestTreeCoefficient G k = coefficient G k := by
  classical
  unfold mukherjeeRayGreatestTreeCoefficient coefficient
  apply congrArg Finset.card
  refine Finset.filter_congr ?_
  intro S _
  unfold mukherjeeRayGreatestTreeConnectedForcing connectedForcing
  rw [mukherjeeRayGreatestTreeIsZeroForcing_iff G (S : Set V)]

theorem wishpool_solution : wishpool_target_prop := by
  intro p hp
  refine ⟨p * p.choose 2 + 1, ?_⟩
  intro n hn h
  obtain ⟨V, instV, T, hT, hV, hleaf, hgreatest⟩ := h
  letI : Fintype V := instV
  obtain ⟨W, instW, U, hU, hW, hleafU, k, hk⟩ :=
    GreatestTreeObstruction.result p n hp hn V T hT hV hleaf
  letI : Fintype W := instW
  have hle : mukherjeeRayGreatestTreeCoefficient U k ≤ mukherjeeRayGreatestTreeCoefficient T k :=
    hgreatest W U hU hW hleafU k
  rw [mukherjeeRayGreatestTreeCoefficient_eq U k, mukherjeeRayGreatestTreeCoefficient_eq T k] at hle
  exact (not_le_of_gt hk) hle
