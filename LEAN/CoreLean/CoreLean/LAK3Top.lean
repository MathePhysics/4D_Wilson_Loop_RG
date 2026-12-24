module

public import CoreLean.ScaleCubes
public import CoreLean.CubeSites
public import CoreLean.CubeContour
public import CoreLean.CubeBase
public import CoreLean.RemStepCells
public import CoreLean.DetSetup
public import CoreLean.LAConsGoodBg
public import CoreLean.LAPairKf3

@[expose] public section

/-! # The cubes of the lower levels do not contribute in `Λ`

BALABAN_CORE.tex, after `eq:potential-pair`: "the function of a cube of `𝒢_l` with `l ⩽ n` contains the factor `b_{n+1}`,
which vanishes at the points within `2Ma_n` of `Λ` by the hypothesis on `Λ` and Lemma `lem:scale-partition`(ii), while
the function vanishes outside `□ ⊂ Y ⊂ Λ`". In the form used here: if `ζ_□(y) ≠ 0` for a cube `□` of a lower level
`m < n`, then `|y − y_□| < (2/3)Ma_m` and `y` lies within `10Ma_n` of the complement of `𝒪 = Ω_{n+1}`
(`scale_partition_iii`); the base site `x_□` lies within `a₀/2` of `y_□` (`ef_baseSite`), in `□₀`
(`pt_mem_cube0`), hence in a cell of `π_n` which is a centre cell of the constituent; if these cells lie in `Λ`, then `y`
lies within `2Ma_n` of `Λ`, and the hypothesis on `Λ` (every such point has the distance `≥ 10Ma_n` from the complement of
`𝒪`) is contradicted. So a cube of `consK3` whose centre cells lie in `Λ` is a cube of the step (`consK3_top_of_sub`).
* `consK3_top_of_sub`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkLocal RetainedSmallField StepCubes
  WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N]

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **A cube of `consK3` whose centre cells lie in `Λ` is a cube of the step** (see the module documentation). -/
theorem consK3_top_of_sub (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅)
    (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT) (hmn : S.mM + n ≤ (TT).mT + (TT).k) {Λs : Set (Tor (ellT S.L S.mT))}
    (hΛ : ∀ y x, x ∈ Λs → ‖y - x‖ ≤ 2 * stepSide S n → ∀ w, w ∉ S.Ω (n + 1) → 10 * stepSide S n ≤ ‖y - w‖)
    (i : ConsIdx S n) (hi : i ∈ consK3 S n)
    (hCc : ∀ c ∈ consCc S n mw hmw' hC hmn i, cell (piSide (S := TT) S.mM n) c ⊆ Λs) :
    i ∈ consK3top S n := by
  have hi' := hi
  unfold consK3 at hi'
  obtain ⟨⟨m, k⟩, hx, rfl⟩ := Finset.mem_map.1 hi'
  obtain ⟨-, y, hy⟩ := (Finset.mem_filter.1 hx).2
  refine Finset.mem_filter.2 ⟨hi, ?_⟩
  show (m : ℕ) = n
  by_contra hne
  have hlt : (m : ℕ) < n := lt_of_le_of_ne (Nat.lt_succ_iff.1 m.2) hne
  obtain ⟨hcorner, -, hfar, -⟩ := scale_partition_iii hn hR hΩ m k hy
  obtain ⟨w, hw, hyw⟩ := hfar n hlt le_rfl
  -- the base site lies in `□₀`, in a centre cell of the constituent
  have hmk : (m : ℕ) + 1 ≤ S.k := by omega
  have hxb : baseSite S m k.1 ∈ fineSet S (cube0 S m k.1) := by
    rw [baseSite_eq_pt S m k.1]
    exact pt_mem_cube0 hmk h10 k.1 (fun _ => by
      show 6 * S.L ^ (S.mM + (m : ℕ)) < 2 * (6 * S.L ^ (S.mM + (m : ℕ)))
      have := Nat.one_le_pow (S.mM + (m : ℕ)) S.L S.Lpos; omega)
  have hs : 0 < piSide (S := TT) S.mM n := piSide_pos (S := TT) S.mM n
  obtain ⟨c, hcL, hcm⟩ := cells_cover hs (S.ef (baseSite S m k.1))
  have hcC : c ∈ consCc S n mw hmw' hC hmn (.inr ⟨m, k⟩) := by
    show c ∈ hatCells S n mw hmw' hC hmn (cube0 S m k.1)
    exact Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hcL, baseSite S m k.1, hxb, hcm⟩
  have hxΛ : S.ef (baseSite S m k.1) ∈ Λs := hCc c hcC hcm
  -- the distances
  have hp : 0 < ellT S.L S.mT := by unfold ellT; have := S.Lpos; positivity
  have hdb : ‖cornerPt S m k.1 - S.ef (baseSite S m k.1)‖ ≤ a0 S / 2 := by
    have ha : 0 ≤ a0 S / 2 := by have := a0_pos S; positivity
    refine (pi_norm_le_iff_of_nonneg ha).2 fun ν => ?_
    show ‖cornerPt S m k.1 ν - S.ef (baseSite S m k.1) ν‖ ≤ _
    rw [ef_baseSite, sub_add_cancel_left, norm_neg]
    exact (StepCubes.norm_coe_le_abs hp _).trans (le_of_eq (abs_of_nonneg ha))
  have hsm : a0 S ≤ stepSide S m := by
    rw [stepSide_eq]
    have h1 : (1 : ℝ) ≤ ((S.L ^ (S.mM + (m : ℕ)) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow _ _ S.Lpos
    have := a0_pos S
    nlinarith only [h1, this]
  have hmn' : stepSide S m ≤ stepSide S n := stepSide_le_of_le S hlt.le
  have hd : ‖S.ef y - S.ef (baseSite S m k.1)‖ ≤ 2 * stepSide S n := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (S.ef y) (cornerPt S m k.1) (S.ef (baseSite S m k.1))
    have ha0 := a0_pos S
    linarith only [htri, hcorner, hdb, hsm, hmn', ha0]
  have h1 := hΛ (S.ef y) _ hxΛ hd w hw
  linarith only [h1, hyw]

end RetainedUnit
end CoreLean
