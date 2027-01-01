module

public import CoreLean.WilsonLoop.Core.AlignedPairBoxes
public import CoreLean.WilsonLoop.Core.AverageStepCongr
public import CoreLean.WilsonLoop.Core.DivergenceFormsGrid
public import CoreLean.WilsonLoop.Core.GaugeFixingBridge
public import CoreLean.WilsonLoop.Core.MovedFamilyConstants
public import CoreLean.WilsonLoop.Core.SourceMapBounds
import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.SeqDomLevelSide

/-!
# The averages of a regular gauge field: sources

The first averages `Q'₁ψ` of a `0`-form and `Q^{(2)}_1K` of a `2`-form of run B, read on a
domain `X` of run A with the transports of `M(U)`, keep the suprema and the Hölder numbers of
`ψ`, `K` on `X⁺` up to `C α_r (a₀/a_j)` times the supremum, when the plaquettes of `U` on `X⁺`
are at most `α_r (a₋₁/a_j)²`.

The estimates at the sites and at the pairs of sites are those of `IsRegularAverage`
(`Core/RegularAverages.lean`), for a gauge field on the whole lattice. Here the gauge field is given
on the bonds of `X⁺` only, and the norms are those of sets of the continuum torus.

## Main definitions

* `coarseSites A X`: the sites of `X`, on the lattice of the index `1` of run B.
* `plusCollar s X`: the sites of run B within `6L` steps, a distance `6a₀`, of the sites of `X`.

## Main statements

* `IsRegularAverageSetting.exists_isRegularAverage`: a gauge field on the bonds of `X⁺` agrees on
  the bonds of the collar with a gauge field `U'` on the whole lattice, and `M(U)` is the average of
  `U'` in the sense of `IsRegularAverage`.
* `IsRegularAverageSetting.sup0On_firstQp_le`, `IsRegularAverageSetting.sup2On_firstQ2_le`: the
  suprema of `Q'₁ψ` and `Q^{(2)}_1K` on `X` are at most those of `ψ` and `K` on `X⁺`.
* `IsRegularAverageSetting.holder0On_firstQp_le`, `IsRegularAverageSetting.holder2On_firstQ2_le`:
  the bounds of their Hölder numbers, with the error `C α_r (a₀/a_j)` times the supremum.
* `IsRegularAverageSetting.average_error_le`: the error of the averages in the units of the source.
* `exists_regularAverageSourceBounds`: numbers `C ≥ 1`, `c ∈ (0, 1]` with
  `RegularAverageSourceBounds`.

## Implementation notes

* The gauge field `U'` is `U` on the bonds of the collar and `1` on the other bonds. The averages at
  the sites of `X` do not distinguish the two (`Core/AverageStepCongr.lean`).
* The Hölder numbers on `X⁺` count the pairs whose real box lies in `X⁺`. For the pairs whose box of
  sites lies in the collar this is `IsLocalShift.pairBox_subset_plusDomain`.
* The Hölder number of `K` has the components `μ ≠ ν` only, so that the diagonal of `K` is set to
  `0` (`SecondEntryForms.offDiag`).

## References

Supplement `lem:regular-averages`(i), `def:regular-families`. Core `prop:relative-average`,
`lem:moved-transports`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator Pointwise

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  LatticePaths BlockHolonomies PairTerms

/-- The fine spacing in units of scale `j` is `L^{-j}` (Core `eq:spacings`). -/
theorem Lattices.SeqDom.a0_div_sp (A : SeqDom) (j : ℕ) :
    a0 A / sp A.L A.k j = ((A.L : ℝ) ^ j)⁻¹ := by
  rw [← inv_div, sp_div_a0]

/-- At distance unit `L^j` the Hölder factor changes `a₀/a_j` to `(a₀/a_j)^{1-β}`
(Supplement `lem:regular-averages` (ii), (iii)). -/
theorem Lattices.SeqDom.a0_div_sp_mul_rpow (A : SeqDom) (j : ℕ) (β : ℝ) :
    a0 A / sp A.L A.k j * ((A.L : ℝ) ^ j) ^ β = (a0 A / sp A.L A.k j) ^ (1 - β) := by
  let S : WilsonLoop.Scales := ⟨A.L, A.L_odd, A.three_le_L, A.k, A.mT, A.one_le_mT⟩
  simpa only [← S.eta_eq_spacing_zero, ← S.sp_eq_spacing, Nat.cast_pow] using
    S.spacing_zero_div_mul_rpow j β

variable {N : ℕ} {G : GaugeGroup N}

/-- The fine spacing of run B is at most the spacing of run A at every index, including
`j = 0` (Supplement `def:two-local-sequences`(i), `lem:regular-averages`). -/
theorem Lattices.SeqDom.IsLocalShift.a0_fine_le_sp {A : SeqDom} (s : A.IsLocalShift) (j : ℕ) :
    a0 s.fine ≤ sp A.L A.k j := by
  have hL : (1 : ℝ) ≤ A.L := by exact_mod_cast A.Lpos
  calc
    a0 s.fine ≤ (A.L : ℝ) * a0 s.fine := le_mul_of_one_le_left (a0_pos s.fine).le hL
    _ = a0 A := s.L_mul_a0_fine
    _ ≤ sp A.L A.k j := le_mul_of_one_le_left (a0_pos A).le (one_le_pow₀ hL)

/-- In a one-step shift, the fine spacing `a₋₁` of run B is at most the fine spacing `a₀`
of run A (Supplement `def:two-local-sequences`(i)). -/
theorem Lattices.SeqDom.IsLocalShift.a0_fine_le_a0 {A : SeqDom} (s : A.IsLocalShift) :
    a0 s.fine ≤ a0 A :=
  (s.a0_fine_le_sp 0).trans_eq A.sp_zero

namespace WilsonLoop

variable {A : SeqDom} {s : A.IsLocalShift} {j : ℕ} {X : Set (Tor (ellT A.L A.mT))}

local notation "Coarse" => nn (hS A) A.mT (A.k + 1) 1
local notation "toA" => nn_succ_succ (hS A) A.mT A.k 0

/-! ### The sites of a domain and their collar -/

variable (A X) in
/-- The sites of `T^{(0)}` in `X`, on the lattice of the index `1` of run B. -/
def coarseSites : Finset (Site Coarse) := (finFine A X).image (Site.cast (toA).symm)

theorem fineSet_eq_image_cast_coarseSites :
    fineSet A X = Site.cast toA '' (coarseSites A X : Set (Site Coarse)) := by
  ext y
  simp [coarseSites, Set.image_image]

theorem mem_coarseSites {y : Site Coarse} : y ∈ coarseSites A X ↔ A.ef (y.cast toA) ∈ X := by
  change _ ↔ y.cast toA ∈ fineSet A X
  rw [fineSet_eq_image_cast_coarseSites, Site.mem_image_cast, Site.cast_symm_cast, Finset.mem_coe]

variable (s X) in
/-- **The collar of `X`**: the sites of run B within `6L` steps of the sites of `X`
(Supplement `def:regular-families`). -/
def plusCollar : Finset (Site (SequenceAverages.N0 s.fine)) :=
  siteNbhd (s.blockCentres (finFine A X)) (6 * A.L)

/-- The collar of `X` consists of sites of `X⁺`. -/
theorem plusCollar_subset :
    (plusCollar s X : Set (Site (SequenceAverages.N0 s.fine))) ⊆
      fineSet s.fine (plusDomain A X) :=
  s.siteNbhd_blockCentres_subset_fineSet_plusDomain fun _ ↦ mem_finFine.1

/-- The sites within `6L` steps of the centre of the block of a site of `X` lie in the collar. -/
theorem mem_plusCollar_of_dinf_up_le {y : Site Coarse} (hy : y ∈ coarseSites A X)
    {x : Site (SequenceAverages.N0 s.fine)}
    (hx : Blocks.dinf x (up (hS A) A.mT (A.k + 1) 0 y) ≤ 6 * (2 * hS A + 1)) :
    x ∈ plusCollar s X := by
  refine mem_siteNbhd.2 ⟨_, IsLocalShift.mem_blockCentres.2
    ⟨y.cast toA, mem_finFine.2 (mem_coarseSites.1 hy), rfl⟩, ?_⟩
  rw [s.fineBase_cast, L_eq A]
  exact hx

/-- Sites within `6L` steps of the block centre of a site of `X` lie in `X⁺`
(Supplement `def:regular-families`). -/
theorem mem_fineSet_plusDomain_of_dinf_up_le {y : Site Coarse} (hy : y ∈ coarseSites A X)
    {x : Site (SequenceAverages.N0 s.fine)}
    (hx : Blocks.dinf x (up (hS A) A.mT (A.k + 1) 0 y) ≤ 6 * (2 * hS A + 1)) :
    x ∈ fineSet s.fine (plusDomain A X) :=
  plusCollar_subset (mem_plusCollar_of_dinf_up_le hy hx)

/-- A bond based within `6L - 2` steps of the block centre of a site of `X` is interior to `X⁺`.
The two extra steps cover every corner of its incident plaquettes (Supplement
`def:regular-families`, `lem:regular-averages`(i)). -/
theorem isInteriorBond_of_dinf_up_add_two_le {y : Site Coarse} (hy : y ∈ coarseSites A X)
    (κ : Fin 4) {x : Site (SequenceAverages.N0 s.fine)}
    (hx : Blocks.dinf x (up (hS A) A.mT (A.k + 1) 0 y) + 2 ≤ 6 * (2 * hS A + 1)) :
    IsInteriorBond s.fine (fineSet s.fine (plusDomain A X)) κ x := by
  refine isInteriorBond_of_near_two (S := s.fine) (fun z hz ↦ ?_) κ
  refine mem_fineSet_plusDomain_of_dinf_up_le hy ((Blocks.dinf_triangle z x _).trans ?_)
  omega

/-- The real box of a pair whose box of sites lies in the collar lies in `X⁺`. -/
theorem pairBox_subset_of_plusCollar (O : Finset (Fin 4 → ℤ)) (hO : O.Nonempty)
    (x x' : Site (SequenceAverages.N0 s.fine))
    (h : ∀ z ∈ boxHull ((O : Set (Fin 4 → ℤ)) ∪ (displacement x x' +ᵥ (O : Set (Fin 4 → ℤ)))),
      ofs x z ∈ plusCollar s X) : pairBox s.fine O hO x x' ⊆ plusDomain A X :=
  s.pairBox_subset_plusDomain (fun _ ↦ mem_finFine.1) hO h

/-! ### The gauge field of the setting -/

namespace IsRegularAverageSetting

variable {U : Config N (SequenceAverages.N0 s.fine)} {αr : ℝ}

/-- The plaquettes of the gauge field of the setting, in steps of the lattice:
`α_r (a_{-1}/a_j)² = α_r/L^{2(j+1)}`. The trivial plaquettes `μ = ν` are included. -/
theorem plaqBoundHS (h : IsRegularAverageSetting G s j X U αr) :
    PlaqBoundHS U (fineSet s.fine (plusDomain A X)) (αr / ((A.L : ℝ) ^ (j + 1)) ^ 2) := by
  intro μ ν x hx
  obtain rfl | hμν := eq_or_ne μ ν
  · rw [plaq_self, Units.val_one, sub_self, SupportCont.hs_zero]
    have := h.nonneg
    positivity
  · refine (h.plaq_le μ ν x hμν hx).trans_eq ?_
    rw [← s.curvature_eq, ← A.sp_shift j]

/-- **The setting of `lem:regular-averages` on the finite lattices**: the gauge field `U` of `X⁺`
agrees on the bonds of the collar of `X` with a gauge field `U'` of the whole lattice, and `M(U)` is
the average of `U'` on `X`, with plaquettes at most `α_r/L^{2(j+1)}` on the collar. -/
theorem exists_isRegularAverage (h : IsRegularAverageSetting G s j X U αr) :
    ∃ U' : Config N (SequenceAverages.N0 s.fine), EqOnBondsIn (plusCollar s X) U U' ∧
      IsRegularAverage (h := hS A) (m := A.mT) (k := A.k + 1) (j := 0) G U'
        (Mcfg (hS A) A.mT (A.k + 1) (fun _ ↦ True)
          (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) 0 U)
        (coarseSites A X) (plusCollar s X) (αr / ((A.L : ℝ) ^ (j + 1)) ^ 2) := by
  have hmem (b : bondsIn (plusCollar s X)) : U b.1.1 b.1.2 ∈ G.carrier :=
    h.mem_carrier _ _ ⟨plusCollar_subset (mem_bondsIn.1 b.2).1,
      plusCollar_subset (mem_bondsIn.1 b.2).2⟩
  set F : SupportField G (plusCollar s X) := fun b ↦ ⟨U b.1.1 b.1.2, hmem b⟩
  have hU : EqOnBondsIn (plusCollar s X) U (F.extend 1).toConfig := fun b hb ↦
    (congrArg Subtype.val (F.extend_of_mem 1 hb)).symm
  refine ⟨_, hU, (F.extend 1).isGField_toConfig, ?_, fun μ ν x hx ↦ ?_,
    fun z hz x hx ↦ mem_plusCollar_of_dinf_up_le hz hx, fun κ z hz _ ↦ ?_⟩
  · have := h.nonneg
    positivity
  · have e := plaq_congr_of_plaqIn (eqOnBondsIn_iff_eqOnBondsOf.1 hU) hx
    exact (congrArg (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ hs (W.val - 1)) e).symm.trans_le
      (h.plaqBoundHS.mono plusCollar_subset le_rfl μ ν x hx)
  · exact (Mcfg_apply_eq_avgM_of_loopsIn (fun _ _ _ ↦ trivial) fun _ _ ↦ rfl).trans
      (avgM_congr_of_collar (four_mul_hS_add_two_le_nn s.fine A.k.succ_pos) hU
        (fun x hx ↦ mem_plusCollar_of_dinf_up_le hz hx) κ)

/-! ### The four bounds -/

/-- The error of the averages in the units of Supplement `lem:regular-averages`:
`s ω ≤ α_r a_0/a_j` for the distance `s = a_j/a_0` and the bound `ω = α_r (a_{-1}/a_j)²` of the
plaquettes. -/
theorem average_error_le (hα : 0 ≤ αr) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) :
    C * (A.L ^ j : ℕ) * (αr / ((A.L : ℝ) ^ (j + 1)) ^ 2) * M ≤
      C * αr * (a0 A / sp A.L A.k j) * M := by
  have hL : (1 : ℝ) ≤ A.L := by exact_mod_cast A.Lpos
  have hs : (1 : ℝ) ≤ (A.L : ℝ) ^ j := one_le_pow₀ hL
  have h₁ : (A.L : ℝ) ^ j * (αr / ((A.L : ℝ) ^ (j + 1)) ^ 2) ≤ αr * ((A.L : ℝ) ^ j)⁻¹ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), pow_succ]
    calc (A.L : ℝ) ^ j * αr ≤ (A.L : ℝ) ^ j * αr * (A.L : ℝ) ^ 2 :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
      _ = αr * ((A.L : ℝ) ^ j)⁻¹ * ((A.L : ℝ) ^ j * A.L) ^ 2 := by field_simp
  rw [A.a0_div_sp, Nat.cast_pow, mul_assoc C _ (αr / _), mul_assoc C αr]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hC) hM

/-- The torus of run B is larger than four times the scale `a_j` in each direction (used for the
Hölder numbers of Supplement `lem:regular-averages`). -/
theorem four_mul_pow_succ_lt (h : IsRegularAverageSetting G s j X U αr) :
    4 * (s.fine.L ^ (j + 1)) < SequenceAverages.N0 s.fine :=
  (IsLocalShift.four_mul_pow_lt_coarse (A := s.fine) (Nat.succ_le_succ h.le_k)).trans_eq
    (nn_succ_succ (hS s.fine) s.fine.mT s.fine.k 0)

section Bounds

variable [CompactSpace G.carrier] {r β : ℝ}

/-- **`‖Q'₁ψ‖_∞ ≤ ‖ψ‖_∞`** (Supplement `lem:regular-averages`(i), the first bound). -/
theorem sup0On_firstQp_le (h : IsRegularAverageSetting G s j X U αr) (hG : G.LieInput)
    (hr : G.IsLogRadius r) (hω : Real.sqrt N * (4 * (2 * hS A + 1 : ℕ) ^ 2 *
      (αr / ((A.L : ℝ) ^ (j + 1)) ^ 2)) ≤ GaugeGroup.meanRadiusOf r)
    (ψ : Form0 N (SequenceAverages.N0 s.fine)) :
    sup0On A X (firstQp U ψ) ≤ sup0On s.fine (plusDomain A X) ψ := by
  obtain ⟨U', hU, H⟩ := h.exists_isRegularAverage
  refine sup0On_cast_le (h := toA) fineSet_eq_image_cast_coarseSites
    (F := ⟨0, QpStep (hS A) A.mT (A.k + 1) 0 U ψ, 0⟩) (supOn_nonneg fun _ ↦ norm_nonneg _)
    fun y hy ↦ ?_
  have e := QpStep_congr_of_collar (four_mul_hS_add_two_le_nn s.fine A.k.succ_pos) hU
    (fun x hx ↦ mem_plusCollar_of_dinf_up_le hy hx) ψ
  exact (congrArg norm e).trans_le (H.norm_QpStep_apply_le hG hr hω
    (fun x hx ↦ le_supOn (f := fun x ↦ ‖ψ x‖) (plusCollar_subset hx)) hy)

/-- A `2`-form with the diagonal set to `0` is at most `‖K‖_∞` at the plaquettes of the collar. -/
private theorem norm_offDiag_le (F : SecondEntryForms N (SequenceAverages.N0 s.fine))
    (μ ν : Fin 4) (x : Site (SequenceAverages.N0 s.fine))
    (hx : ∀ v ∈ plaqCell μ ν, ofs x v ∈ plusCollar s X) :
    ‖F.offDiag.K μ ν x‖ ≤ sup2On s.fine (plusDomain A X) F.K := by
  obtain rfl | hμν := eq_or_ne μ ν
  · rw [F.offDiag_K_self, norm_zero]
    exact supOn_nonneg fun _ ↦ norm_nonneg _
  · rw [F.offDiag_K_of_ne hμν]
    exact le_supOn (a := (μ, ν, x))
      (f := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 s.fine) ↦ ‖F.K q.1 q.2.1 q.2.2‖)
      ⟨hμν, plaqIn_mono s.fine plusCollar_subset
        (plaqIn_coe_iff.2 (plaqCorners_subset_of_forall_plaqCell hx))⟩

/-- At the sites of `X`, off the diagonal, `Q^{(2)}_1K` is the average at the gauge field `U'` of
the form `K` with the diagonal set to `0`. -/
private theorem offDiag_Q2step_eq {U' : Config N (SequenceAverages.N0 s.fine)}
    (hU : EqOnBondsIn (plusCollar s X) U U')
    (F : SecondEntryForms N (SequenceAverages.N0 s.fine)) {y : Site Coarse}
    (hy : y ∈ coarseSites A X) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    Q2step (hS A) A.mT (A.k + 1) 0 U F.K μ ν y =
      Q2step (hS A) A.mT (A.k + 1) 0 U' F.offDiag.K μ ν y :=
  Q2step_congr_of_collar hU (fun _ hx ↦ mem_plusCollar_of_dinf_up_le hy hx)
    (funext fun x ↦ (F.offDiag_K_of_ne hμν x).symm)

omit [CompactSpace G.carrier] in
/-- **`‖Q^{(2)}_1K‖_∞ ≤ ‖K‖_∞`** (Supplement `lem:regular-averages`(i), the second bound), for
plaquettes of any size. -/
theorem sup2On_firstQ2_le (h : IsRegularAverageSetting G s j X U αr)
    (K : Form2 N (SequenceAverages.N0 s.fine)) :
    sup2On A X (firstQ2 U K) ≤ sup2On s.fine (plusDomain A X) K := by
  obtain ⟨U', hU, H⟩ := h.exists_isRegularAverage
  refine (supOn_le_iff (supOn_nonneg fun _ ↦ norm_nonneg _)).2 fun ⟨μ, ν, y⟩ ⟨hμν, hy⟩ ↦ ?_
  obtain ⟨y, rfl⟩ : ∃ x : Site Coarse, x.cast toA = y :=
    ⟨y.cast (toA).symm, Site.cast_cast_symm _ y⟩
  have hy' : y ∈ coarseSites A X := mem_coarseSites.2 hy.1
  have e := (Form2.cast_apply_cast toA (Q2step (hS A) A.mT (A.k + 1) 0 U K) μ ν y).trans
    (offDiag_Q2step_eq hU ⟨K, 0, 0⟩ hy' hμν)
  exact (congrArg norm e).trans_le
    (H.norm_Q2step_apply_le (norm_offDiag_le ⟨K, 0, 0⟩ μ ν) hy')

/-- **`‖Q'₁ψ‖_β ≤ ‖ψ‖_β + C α_r (a₀/a_j) ‖ψ‖_∞`** (Supplement `lem:regular-averages`(i), the third
bound), with `C = averageConst N h`. -/
theorem holder0On_firstQp_le (h : IsRegularAverageSetting G s j X U αr) (hG : G.LieInput)
    (hr : G.IsLogRadius r) (hω : Real.sqrt N * (4 * (2 * hS A + 1 : ℕ) ^ 2 *
      (αr / ((A.L : ℝ) ^ (j + 1)) ^ 2)) ≤ GaugeGroup.meanRadiusOf r) (hβ : β ≤ 1)
    (ψ : Form0 N (SequenceAverages.N0 s.fine)) :
    holder0On A X j (s.twoRunAverage U) β (firstQp U ψ) ≤
      holder0On s.fine (plusDomain A X) (j + 1) U β ψ +
        averageConst N (hS A) * αr * (a0 A / sp A.L A.k j) *
          sup0On s.fine (plusDomain A X) ψ := by
  obtain ⟨U', hU, H⟩ := h.exists_isRegularAverage
  have hM : 0 ≤ sup0On s.fine (plusDomain A X) ψ := supOn_nonneg fun _ ↦ norm_nonneg _
  have hH : 0 ≤ holder0On s.fine (plusDomain A X) (j + 1) U β ψ := holderNormOn_nonneg
  have hC := averageConst_nonneg N (hS A)
  have hα := h.nonneg
  have hf := (holderBoundOn_of_holder0On_le (Y := plusCollar s X) hH le_rfl
    fun x x' ↦ pairBox_subset_of_plusCollar siteOffsets siteOffsets_nonempty x x').congr hU
      h.four_mul_pow_succ_lt fun _ ↦ zero_mem_siteCell
  rw [IsLocalShift.fine_L, pow_succ', L_eq A] at hf
  have hg := H.holderBoundOn_QpStep (M := sup0On s.fine (plusDomain A X) ψ) (Nat.succ_pos _)
    hG hr hω hβ
    (by rw [← L_eq A]; exact IsLocalShift.four_mul_pow_lt_coarse h.le_k) hf
    fun x hx ↦ le_supOn (f := fun x ↦ ‖ψ x‖) (plusCollar_subset hx)
  rw [← L_eq A] at hg
  have hg' := hg.congr_fun (g := fun _ ↦ QpStep (hS A) A.mT (A.k + 1) 0 U ψ) fun _ y hy ↦
    QpStep_congr_of_collar (four_mul_hS_add_two_le_nn s.fine A.k.succ_pos) hU
      (fun x hx ↦ mem_plusCollar_of_dinf_up_le
        (by simpa [ofs_zero] using hy 0 zero_mem_siteCell) hx) ψ
  exact (holder0On_cast_le (h := toA) fineSet_eq_image_cast_coarseSites
    (F := ⟨0, QpStep (hS A) A.mT (A.k + 1) 0 U ψ, 0⟩) (by positivity) hg').trans
    (add_le_add_right (average_error_le h.nonneg hC hM) _)

/-- **`‖Q^{(2)}_1K‖_β ≤ ‖K‖_β + C α_r (a₀/a_j) ‖K‖_∞`** (Supplement `lem:regular-averages`(i), the
fourth bound), with `C = averageConst N h`. -/
theorem holder2On_firstQ2_le [NeZero N] (h : IsRegularAverageSetting G s j X U αr) (hG : G.LieInput)
    (hr : G.IsLogRadius r) (hω : Real.sqrt N * (4 * (2 * hS A + 1 : ℕ) ^ 2 *
      (αr / ((A.L : ℝ) ^ (j + 1)) ^ 2)) ≤ r) (hβ : β ≤ 1)
    (K : Form2 N (SequenceAverages.N0 s.fine)) :
    holder2On A X j (s.twoRunAverage U) β (firstQ2 U K) ≤
      holder2On s.fine (plusDomain A X) (j + 1) U β K +
        averageConst N (hS A) * αr * (a0 A / sp A.L A.k j) *
          sup2On s.fine (plusDomain A X) K := by
  obtain ⟨U', hU, H⟩ := h.exists_isRegularAverage
  set F : SecondEntryForms N (SequenceAverages.N0 s.fine) := ⟨K, 0, 0⟩
  have hM : 0 ≤ sup2On s.fine (plusDomain A X) K := supOn_nonneg fun _ ↦ norm_nonneg _
  have hH : 0 ≤ holder2On s.fine (plusDomain A X) (j + 1) U β K := holderNormOn_nonneg
  have hC := averageConst_nonneg N (hS A)
  have hα := h.nonneg
  have hf := (holderBoundOn_offDiag_K_of_holder2On_le (Y := plusCollar s X) (F := F) hH le_rfl
    fun μ ν x x' ↦ pairBox_subset_of_plusCollar _ (squareOffsets_nonempty μ ν) x x').congr hU
      h.four_mul_pow_succ_lt fun i : Fin 4 × Fin 4 ↦ zero_mem_plaqCell i.1 i.2
  rw [IsLocalShift.fine_L, pow_succ', L_eq A] at hf
  have hg := H.holderBoundOn_Q2step (Nat.succ_pos _) hG hr hω hβ
    (by rw [← L_eq A]; exact IsLocalShift.four_mul_pow_lt_coarse h.le_k) hf (norm_offDiag_le F)
  rw [← L_eq A] at hg
  -- the average of the form with the diagonal set to `0` has the same components `μ ≠ ν` on `X`
  set F₁ : SecondEntryForms N Coarse := ⟨Q2step (hS A) A.mT (A.k + 1) 0 U' F.offDiag.K, 0, 0⟩
  have hN : 2 * (A.L ^ j + 2) < SequenceAverages.N0 A := by
    have h₁ : 4 * A.L ^ j < SequenceAverages.N0 A :=
      (IsLocalShift.four_mul_pow_lt_coarse h.le_k).trans_eq toA
    have h₂ := A.three_le_L.trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 h.one_le) A.L)
    omega
  have e : holder2On A X j (s.twoRunAverage U) β (firstQ2 U K) =
      holder2On A X j (s.twoRunAverage U) β (F₁.cast toA).K := by
    refine holder2On_congr hN fun μ ν y hμν hy ↦ ?_
    obtain ⟨y, rfl⟩ : ∃ x : Site Coarse, x.cast toA = y :=
      ⟨y.cast (toA).symm, Site.cast_cast_symm _ y⟩
    rw [SecondEntryForms.cast_K_apply_cast]
    exact (Form2.cast_apply_cast toA _ μ ν y).trans
      (offDiag_Q2step_eq hU F (mem_coarseSites.2 hy.1) hμν)
  rw [e]
  exact (holder2On_cast_le (h := toA) fineSet_eq_image_cast_coarseSites (F := F₁)
    (by positivity) hg).trans
    (add_le_add_right (average_error_le h.nonneg hC hM) _)

end Bounds

end IsRegularAverageSetting

/-- **Supplement `lem:regular-averages`(i)**: the numbers `C ≥ 1`, `c ∈ (0, 1]` exist, depending
on `L` and `G` only. -/
theorem exists_regularAverageSourceBounds [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ C c : ℝ, 1 ≤ C ∧ c ∈ Ioc (0 : ℝ) 1 ∧ RegularAverageSourceBounds G L C c := by
  have hG := GaugeGroup.lieInput_of_isClosed G.isClosed_mats
  obtain ⟨c, hc, hc₁, r, hr, hsmall⟩ := IsLocalShift.exists_curvature_bound G G.isClosed_mats
  have hC := averageConst_nonneg N ((L - 1) / 2)
  refine ⟨1 + averageConst N ((L - 1) / 2), c, by linarith, ⟨hc, hc₁⟩, ?_⟩
  rintro A s rfl j X U αr h hαc β hβ K ψ
  have hω : Real.sqrt N * (4 * (2 * hS A + 1 : ℕ) ^ 2 * (αr / ((A.L : ℝ) ^ (j + 1)) ^ 2)) ≤
      GaugeGroup.meanRadiusOf r := by
    rw [← L_eq A]
    exact hsmall αr h.nonneg hαc A.L j A.Lpos
  have hα := h.nonneg
  have ha : 0 ≤ a0 A / sp A.L A.k j := div_nonneg (a0_pos A).le (Lattices.sp_pos A.Lpos j).le
  have hle : averageConst N (hS A) ≤ 1 + averageConst N ((A.L - 1) / 2) :=
    le_add_of_nonneg_left zero_le_one
  refine ⟨h.sup0On_firstQp_le hG hr hω ψ, h.sup2On_firstQ2_le K,
    (h.holder0On_firstQp_le hG hr hω hβ.2.le ψ).trans ?_,
    (h.holder2On_firstQ2_le hG hr (hω.trans hr.meanRadiusOf_le) hβ.2.le K).trans ?_⟩ <;>
  · gcongr
    exact supOn_nonneg fun _ ↦ norm_nonneg _

end WilsonLoop

end CoreLean
