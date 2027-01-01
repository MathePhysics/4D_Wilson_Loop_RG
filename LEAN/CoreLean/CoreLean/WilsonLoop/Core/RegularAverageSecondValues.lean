module

public import CoreLean.WilsonLoop.Core.MovedFamilyConstants
public import CoreLean.WilsonLoop.Core.RegularAverageSource
import CoreLean.WilsonLoop.Core.ChangeOfBaseCurrent
import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.PullFormsBounds
import CoreLean.WilsonLoop.Core.TwoLatticeProducts

/-!
# The averages of a regular gauge field: the values in `𝔤^c` of the second entry

The second entry `D^*_{M(U)}Q^{(2)}_1K + D_{M(U)}Q'_1ψ + 𝓛(U)ᵀp` of the pull-back has its values in
`𝔤^c` at every bond of `X`, the bonds at the boundary of `X` included.

## Main statements

* `IsRegularAverageSetting.exists_twoRunAverage_mem`: `M(U)` has its values in `G` at the bonds
  from a coarse site whose sites within `5L` of the centre of its block lie in the collar of `X`.
* `exists_pullSecond_mem_lieC`: the values of the second entry, for `α_r ≤ c(L, G)`.

## Implementation notes

The backward differences of `D^*` at a bond of `X` read `Q^{(2)}_1K` and `M(U)` at the sites
`x - e_ν`, which may lie outside `X`. The averages there read `U` and `K` within `4L` and `5L` fine
steps of the centre of the block of `x - e_ν`, hence within `6L` steps of that of `x`: in the collar
of `X`, which lies in `X⁺`. No enlargement of `X` is needed.

## References

Supplement `lem:regular-averages` (all forms have their values in `𝔤^c`), `eq:pull-back`,
`eq:two-form-average`, `def:regular-families`. Core `def:average`, `lem:average-domain`(i).
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedVariational PairConcrete LatticePaths AverageHolo RelativeAverage WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace WilsonLoop

variable {A : SeqDom} {s : A.IsLocalShift} {j : ℕ} {X : Set (Tor (ellT A.L A.mT))}

local notation "Coarse" => nn (hS A) A.mT (A.k + 1) 1
local notation "toA" => nn_succ_succ (hS A) A.mT A.k 0

/-- The sites within `5L` steps of the centre of the block of `y - e_ν`, for a site `y` of `X`, lie
in the collar of `X` (Supplement `def:regular-families`). -/
theorem mem_plusCollar_of_dinf_up_sub_unit_le {y : Site Coarse} (hy : y ∈ coarseSites A X)
    (ν : Fin 4) {x : Site (SequenceAverages.N0 s.fine)}
    (hx : Blocks.dinf x (up (hS A) A.mT (A.k + 1) 0 (y - unit _ ν)) ≤ 5 * (2 * hS A + 1)) :
    x ∈ plusCollar s X := by
  refine mem_plusCollar_of_dinf_up_le hy ((Blocks.dinf_triangle _ _ _).trans
    ((add_le_add hx (dinf_up_up A.k.succ_pos (y - unit _ ν) y).le).trans ?_))
  have := Nat.mul_le_mul_left (2 * hS A + 1) (dinf_sub_unit y ν)
  omega

/-- **`M(U)` has its values in `G` near `X`** (Core `lem:average-domain`(i), `def:average`): for
`α_r ≤ c`, with `c > 0` depending on `L` and `G` only, at the bonds from a coarse site whose sites
within `5L` of the centre of its block lie in the collar of `X`. The coarse site itself need not lie
in `X`. -/
theorem IsRegularAverageSetting.exists_twoRunAverage_mem [NeZero N] (hG : IsClosed G.mats)
    (L : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∀ {A : SeqDom} {s : A.IsLocalShift}, A.L = L →
    ∀ {j : ℕ} {X : Set (Tor (ellT A.L A.mT))} {U : Config N (SequenceAverages.N0 s.fine)} {αr : ℝ},
      IsRegularAverageSetting G s j X U αr → αr ≤ c →
    ∀ z : Site (nn (hS A) A.mT (A.k + 1) 1),
      (∀ x, Blocks.dinf x (up (hS A) A.mT (A.k + 1) 0 z) ≤ 5 * (2 * hS A + 1) →
        x ∈ plusCollar s X) →
      ∀ κ, s.twoRunAverage U κ (z.cast (nn_succ_succ (hS A) A.mT A.k 0)) ∈ G.carrier := by
  obtain ⟨c, hc, hmem⟩ := dataExtension_avgM_mem_on_two_blocks G hG ((L - 1) / 2)
  refine ⟨c, hc, ?_⟩
  rintro A s rfl j X U αr h hαc z hz κ
  obtain ⟨U', hU, H⟩ := h.exists_isRegularAverage
  have e : s.twoRunAverage U κ (z.cast (nn_succ_succ (hS A) A.mT A.k 0)) =
      avgM U' (up (hS A) A.mT (A.k + 1) 0 z) κ (hS A) :=
    (Config.cast_apply_cast (nn_succ_succ (hS A) A.mT A.k 0) _ κ z).trans <|
      (Mcfg_apply_eq_avgM_of_loopsIn (inN := fun _ ↦ True) (fun _ _ _ ↦ trivial)
        fun _ _ ↦ rfl).trans <|
        avgM_congr_of_near (h := hS A) (m := A.mT) (k := A.k + 1) (j := 0)
          (four_mul_hS_add_two_le_nn s.fine A.k.succ_pos) hU
          (fun x hx ↦ hz x (hx.trans (by omega))) κ
  have hbox : RetainedAxialSmallness.twoBlocks (up (hS A) A.mT (A.k + 1) 0 z) (hS A) κ ⊆
      (plusCollar s X : Set (Site (SequenceAverages.N0 s.fine))) := fun x hx ↦ by
    refine hz x ((dinf_le_of_mem_boxR_of_bounds (d := 3 * hS A + 1) hx fun σ ↦ ?_).trans (by omega))
    simp only [AxialReference.loB, AxialReference.hiB]
    split <;> omega
  have hL : (1 : ℝ) ≤ A.L := by exact_mod_cast A.Lpos
  exact Set.mem_of_eq_of_mem e (hmem U' H.isGField _ κ _ H.nonneg
    ((div_le_self h.nonneg (one_le_pow₀ (one_le_pow₀ hL))).trans hαc)
    (H.plaq_le.mono hbox le_rfl))

/-- **The values in `𝔤^c` of the second entry of the pull-back** (Supplement
`lem:regular-averages`, "all forms have their values in `𝔤^c`", `eq:pull-back`): in the setting of
the lemma with `α_r ≤ c`, at every bond of `X`, the bonds at the boundary included. -/
theorem exists_pullSecond_mem_lieC [NeZero N] [CompactSpace G.carrier] (L : ℕ) :
    ∃ c : ℝ, c ∈ Ioc (0 : ℝ) 1 ∧
    ∀ {A : SeqDom} (s : A.IsLocalShift), A.L = L →
    ∀ {j : ℕ} {X : Set (Tor (ellT A.L A.mT))} {U : Config N (SequenceAverages.N0 s.fine)} {αr : ℝ},
      IsRegularAverageSetting G s j X U αr → αr ≤ c →
    ∀ (K : Form2 N (SequenceAverages.N0 s.fine)) (ψ : Form0 N (SequenceAverages.N0 s.fine))
      (p : Form1 N (SequenceAverages.N0 s.fine)),
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet s.fine (plusDomain A X)) μ ν x → K μ ν x ∈ G.lieC) →
      (∀ x ∈ fineSet s.fine (plusDomain A X), ψ x ∈ G.lieC) →
      (∀ μ x, IsInteriorBond s.fine (fineSet s.fine (plusDomain A X)) μ x → p μ x ∈ G.lieC) →
      ∀ μ, ∀ x ∈ bondsOf (fineSet A X) μ,
        Ds2 (aC A) (s.twoRunAverage U) (firstQ2 U K) μ x +
          D0 (aC A) (s.twoRunAverage U) (firstQp U ψ) μ x + s.torusLiftT U p μ x ∈ G.lieC := by
  have hG := GaugeGroup.lieInput_of_isClosed G.isClosed_mats
  obtain ⟨c, hc, hM⟩ := IsRegularAverageSetting.exists_twoRunAverage_mem G.isClosed_mats L
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  refine ⟨min (min c 1) (1 / 512 / Real.sqrt N), ⟨by positivity,
    (min_le_left _ _).trans (min_le_right _ _)⟩, ?_⟩
  intro A s hA j X U αr h hαr K ψ p hK hψ hp μ x hx
  have hαc : αr ≤ c := hαr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hαN : Real.sqrt N * αr ≤ 1 / 512 :=
    (le_div_iff₀' hN).1 (hαr.trans (min_le_right _ _))
  obtain ⟨y, rfl⟩ : ∃ y, Site.cast (nn_succ_succ (hS A) A.mT A.k 0) y = x :=
    ⟨x.cast (nn_succ_succ (hS A) A.mT A.k 0).symm, Site.cast_cast_symm _ x⟩
  have hy : y ∈ coarseSites A X := mem_coarseSites.2 hx.1
  have hsub (ν : Fin 4) : y.cast (nn_succ_succ (hS A) A.mT A.k 0) - unit _ ν =
      (y - unit _ ν).cast (nn_succ_succ (hS A) A.mT A.k 0) := by
    rw [Site.cast_sub, Site.cast_unit]
  have hnear (ν : Fin 4) (z) := mem_plusCollar_of_dinf_up_sub_unit_le (s := s) hy ν (x := z)
  refine (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem ?_ ?_)
    (h.torusLiftT_mem_lieC hG hαN hp μ hx.1)
  · refine Ds2_mem_lieC hG (fun ν ↦ ?_) fun ν hν ↦ ⟨h.firstQ2_mem_lieC hG (hK ν μ · hν) hx.1, ?_⟩
    · rw [hsub]
      exact hM hA h hαc _ (hnear ν) ν
    · rw [hsub]
      exact h.firstQ2_mem_lieC_of_near hG (hK ν μ · hν) (hnear ν)
  · exact CoreLean.D0_mem_lieC hG
      (hM hA h hαc y (fun z hz ↦ mem_plusCollar_of_dinf_up_le hy (hz.trans (by omega))) μ)
      (h.firstQp_mem_lieC hG hαN hψ hx.1) (h.firstQp_mem_lieC hG hαN hψ hx.2)

end WilsonLoop

end CoreLean
