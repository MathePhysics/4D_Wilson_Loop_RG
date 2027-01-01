module

public import CoreLean.WilsonLoop.Core.CurvatureTerm
public import CoreLean.WilsonLoop.Core.FormDefectCurlSources
public import CoreLean.WilsonLoop.Core.FormDefectCurvature
import CoreLean.WilsonLoop.Core.AverageDomain
import CoreLean.WilsonLoop.Core.AverageStepCongr
import CoreLean.WilsonLoop.Core.ComplexAverageUnitary
import CoreLean.WilsonLoop.Core.ConeMeanTransports
import CoreLean.WilsonLoop.Core.PullBackPairs
import CoreLean.WilsonLoop.Core.ScalarDefectDifferences
import CoreLean.WilsonLoop.Core.SmallOnCharts
import CoreLean.WilsonLoop.Core.StraightLiftConfig

/-!
# The sources of the curvature part of the form defect

The curvature part of Supplement `prop:form-defect` is the defect of the Hessian form between the
two runs, plus a term from the plaquettes at the cut of run A (`curvaturePart_eq_add_cut`).
Supplement `lem:curvature-term` gives the sources of the first part for a pair of unitary fields on
the whole tori. A cube condition gives a unitary field on the bonds of a region only, so we pass to
a unitary extension. The second part is supported on the shells of the boundary, where the weight
of [WL] `eq:defect-sources` is one, and it is estimated by Core `eq:hessian`.

## Main definitions

* `MultiscaleAverages.IsUnitaryExtension`: two fields on two consecutive lattices, with unitary
  fields which agree with them on a region where the plaquettes are small.

## Main statements

* `MultiscaleAverages.exists_isUnitaryExtension`: the extension of a field and its average.
* `MultiscaleAverages.IsUnitaryExtension.hessBil_defect_eq`: the identity of
  `lem:curvature-term`, with the sources at the extension.
* `MultiscaleAverages.IsUnitaryExtension.exists_norm_cutSource_le`: the source of the cut.
* `MultiscaleAverages.IsUnitaryExtension.exists_norm_add_mul_norm_le`: all sources at one site.
* `Lattices.SeqDom.IsLocalShift.exists_curvatureSources_of_margin`: the curvature part is
  represented by a gradient source and a value source with the weight of [WL] `eq:defect-sources`.

## Implementation notes

All reading sets are the boxes of the coarse plaquettes which contain the given site, or the boxes
which meet the support of the test. Their sites lie within `2L - 1` fine steps of it. The sources
vanish off the sites next to the Dirichlet domain, where the given field and its extension agree.

## References

Supplement `lem:curvature-term`, `prop:form-defect`, `def:two-local-sequences`,
`lem:average-square`. Core `lem:hessian`, `eq:hessian`, `eq:hessian-form`,
`def:walk-cubes`(iv), `prop:relative-average`(i), (vi), `def:average`, `def:lattices`.
[WL] `eq:shell-norm`, `eq:defect-sources`.
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset

namespace CoreLean

open ConcretePairing PairConcrete Transports WilsonLoop LatticePaths RelativeAverage RegularAverages
  BlockPaths Blocks BlockHolonomies SmallFieldBlocks

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-! ### The boxes of the bonds of a coarse plaquette -/

/-- The blocks of the ends of a bond of a coarse plaquette lie in the box of the plaquette
(Supplement `lem:curvature-term`). -/
theorem regB_subset_boxR_of_contains (hj : j < k) {μ ν κ : Fin 4}
    {y z : Site (nn h m k (j + 1))} (hμν : μ ≠ ν) (hc : Contains μ ν y κ z) :
    RegB (up h m k j z) h ⊆ boxR (up h m k j y) (loD h) (hiD h μ ν) ∧
      RegB (up h m k j (z + unit _ κ)) h ⊆ boxR (up h m k j y) (loD h) (hiD h μ ν) := by
  obtain ⟨h₀, hμ, hν, h₁⟩ := regB_corners_subset_boxR hj hμν y
  rcases hc with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact ⟨h₀, hμ⟩
  · exact ⟨hν, by rwa [add_right_comm]⟩
  · exact ⟨hμ, h₁⟩
  · exact ⟨h₀, hν⟩

variable {U U' : Config N (nn h m k j)} {W W' : Config N (nn h m k (j + 1))}
  {Y : Finset (Site (nn h m k j))} {D : Set (Site (nn h m k j))}

/-- `Q(U)A` at a bond reads `U` on the blocks of its two ends (Core
`prop:relative-average`(i)). -/
theorem Qstep_congr_of_regB (hj : j < k) (hU : EqOnBondsIn Y U U') {κ : Fin 4}
    {y : Site (nn h m k (j + 1))} (h₀ : RegB (up h m k j y) h ⊆ Y)
    (h₁ : RegB (up h m k j (y + unit _ κ)) h ⊆ Y) (A : Form1 N (nn h m k j)) :
    Qstep h m k j U A κ y = Qstep h m k j U' A κ y :=
  Qstep_congr_of_inBoxB (four_mul_add_two_le_nn h m k j hj) hU
    (fun _ hz ↦ mem_of_inBoxB_up hj h₀ h₁ hz) A

/-- The average of `U` at a bond reads `U` on the blocks of its two ends (Core
`def:average`). -/
theorem Mcfg_congr_of_regB (hj : j < k) (hU : EqOnBondsIn Y U U') {κ : Fin 4}
    {y : Site (nn h m k (j + 1))} (h₀ : RegB (up h m k j y) h ⊆ Y)
    (h₁ : RegB (up h m k j (y + unit _ κ)) h ⊆ Y) :
    Mcfg h m k (fun _ ↦ True) logM j U κ y = Mcfg h m k (fun _ ↦ True) logM j U' κ y := by
  rw [Mcfg_LogM, Mcfg_LogM]
  exact avgM_local (four_mul_add_two_le_nn h m k j hj) fun ρ z hz hz' ↦ hU (ρ, z) (mem_bondsIn.2
    ⟨mem_of_inBoxB_up hj h₀ h₁ hz, mem_of_inBoxB_up hj h₀ h₁ hz'⟩)

/-- **A unitary extension on both lattices** (Supplement `def:two-local-sequences`(iii),
`prop:form-defect`): `U'` and `W'` are unitary on the whole tori and agree with `U` and `W` on the
region `Y`, the plaquettes of `U'` in `Y` are at most `ω`, and `W'` is the average of `U'` at the
coarse bonds whose two blocks lie in `Y`. -/
structure IsUnitaryExtension (U U' : Config N (nn h m k j)) (W W' : Config N (nn h m k (j + 1)))
    (Y : Finset (Site (nn h m k j))) (ω : ℝ) : Prop where
  eqOn : EqOnBondsIn Y U U'
  isGaugeField : U'.IsGaugeField
  isGaugeField_coarse : W'.IsGaugeField
  plaqBound : PlaqBoundHS U' (Y : Set (Site (nn h m k j))) ω
  coarse_eq : ∀ κ y, RegB (up h m k j y) h ⊆ Y → RegB (up h m k j (y + unit _ κ)) h ⊆ Y →
    W κ y = W' κ y
  average : ∀ κ y, RegB (up h m k j y) h ⊆ Y → RegB (up h m k j (y + unit _ κ)) h ⊆ Y →
    W' κ y = Mcfg h m k (fun _ ↦ True) logM j U' κ y

variable (N h) in
/-- **The unitary extension of the average** (Supplement `def:two-local-sequences`(iii)): if `U`
agrees on `Y` with a unitary field `U'` with small plaquettes there, the average of `U` agrees on
the coarse bonds of `Y` with a unitary field. The threshold depends on `N` and `h` only. -/
theorem exists_isUnitaryExtension :
    ∃ c : ℝ, 0 < c ∧ ∀ {m k j : ℕ}, j < k → ∀ {U U' : Config N (nn h m k j)}
      {Y : Finset (Site (nn h m k j))} {ω : ℝ}, EqOnBondsIn Y U U' → U'.IsGaugeField → 0 ≤ ω →
      ω ≤ c → PlaqBoundHS U' Y ω →
      ∃ W' : Config N (nn h m k (j + 1)),
        IsUnitaryExtension U U' (Mcfg h m k (fun _ ↦ True) logM j U) W' Y ω := by
  classical
  obtain ⟨c, hc, hω'⟩ := exists_axialGauge_threshold N h one_pos
  refine ⟨c, hc, ?_⟩
  intro m k j hj U U' Y ω hU hU' hω hωc hP
  have hsmall := (hω' ω hω hωc).2
  let W' : Config N (nn h m k (j + 1)) := fun ρ z ↦
    if RegB (up h m k j z) h ⊆ Y ∧ RegB (up h m k j (z + unit _ ρ)) h ⊆ Y then
      Mcfg h m k (fun _ ↦ True) logM j U' ρ z else 1
  have hW' (ρ z) (h₀ : RegB (up h m k j z) h ⊆ Y)
      (h₁ : RegB (up h m k j (z + unit _ ρ)) h ⊆ Y) :
      W' ρ z = Mcfg h m k (fun _ ↦ True) logM j U' ρ z := ite_eq_left ⟨h₀, h₁⟩
  refine ⟨W', hU, hU', fun ρ z ↦ ?_, hP,
    fun κ y h₀ h₁ ↦ (Mcfg_congr_of_regB hj hU h₀ h₁).trans (hW' κ y h₀ h₁).symm, hW'⟩
  unfold W'
  split_ifs with hz
  · rw [Mcfg_LogM]
    refine avgM_mem_unitaryGroup hU' (loopsGood_of_plaqBoundHS hU' (hP.mono ?_ le_rfl)
      (by linarith))
    rw [cPlus_up hj]
    exact Set.union_subset hz.1 hz.2
  · exact one_mem _

/-! ### The defect of the Hessian form for a local field -/

/-- **Supplement `lem:curvature-term`, the identity, for a field which is unitary near the test
only.** The tests and the forms are averaged at `U`, and the sources are those of another pair of
fields `U'`, `W'`, which agrees with `U`, `W` on the region `Y`. The test is carried by `D`, and `Y`
contains the sites within `2L - 1` fine steps of `D`. -/
theorem IsUnitaryExtension.hessBil_defect_eq (hh : 1 ≤ h) (hj : j < k) {a : ℂ} (ha : a ≠ 0)
    {ω : ℝ} (H : IsUnitaryExtension U U' W W' Y ω)
    (hD : ∀ x ∈ D, ∀ z, dinf z x ≤ 4 * h + 1 → z ∈ Y) {F : Form1 N (nn h m k j)}
    (hF : F ∈ Form1.supportedOn (· ∈ D)) (A : Form1 N (nn h m k j)) :
    hessBil (a * (2 * h + 1 : ℕ)) (Qstep h m k j U F) (Qstep h m k j U A) W - hessBil a F A U =
      (∑ μ, ∑ ν, pair0 a (gradU a U F (μ, ν)) (curvSource1On hj a U' W' A Y μ ν)) +
        pairForm1 a F (curvSource0On hj a U' W' A Y) := by
  obtain ⟨hU, -, -, -, hW, -⟩ := H
  have hF' {ρ z} (hz : F ρ z ≠ 0) : z ∈ D ∧ z + unit _ ρ ∈ D := by
    by_contra hb
    exact hz (Form1.mem_supportedOn_iff_forall.1 hF ρ z hb)
  have hbox {μ ν : Fin 4} {y : Site (nn h m k (j + 1))} {x}
      (hx : x ∈ boxR (up h m k j y) (loD h) (hiD h μ ν)) (hxD : x ∈ D) :
      boxR (up h m k j y) (loD h) (hiD h μ ν) ⊆ Y := fun z hz ↦
    hD x hxD z (dinf_le_four_mul_add_one_of_mem_plaqBox hz hx)
  have hfine : hessBil a F A U = hessBil a F A U' := by
    rw [hessBil_comm, hessBil_comm a F]
    refine hessBil_congr a fun μ ν x _ ↦ or_iff_not_imp_left.2 fun hne κ z hc ↦ ⟨rfl, rfl, ?_⟩
    simp only [and_self, not_forall] at hne
    obtain ⟨κ₀, z₀, hc₀, hz₀⟩ := hne
    have hdist {w} (hw : w = x ∨ (∃ σ, w = x + unit _ σ) ∨ ∃ σ τ, w = x + unit _ σ + unit _ τ) :
        dinf w x ≤ 2 := by
      have h₁ (v : Site (nn h m k j)) (σ) := dinf_self_add_unit v σ
      rcases hw with rfl | ⟨σ, rfl⟩ | ⟨σ, τ, rfl⟩
      · simp
      · rw [dinf_comm]; exact (h₁ x σ).trans one_le_two
      · rw [dinf_comm]
        exact (dinf_triangle _ (x + unit _ σ) _).trans (add_le_add (h₁ x σ) (h₁ _ τ))
    have hends {κ z} (hc : Contains μ ν x κ z) : dinf z x ≤ 2 ∧ dinf (z + unit _ κ) x ≤ 2 := by
      rcases hc with ⟨-, rfl | rfl⟩ | ⟨-, rfl | rfl⟩
      · exact ⟨hdist (.inl rfl), hdist (.inr (.inl ⟨_, rfl⟩))⟩
      · exact ⟨hdist (.inr (.inl ⟨_, rfl⟩)), hdist (.inr (.inr ⟨_, _, rfl⟩))⟩
      · exact ⟨hdist (.inr (.inl ⟨_, rfl⟩)), hdist (.inr (.inr ⟨_, _, rfl⟩))⟩
      · exact ⟨hdist (.inl rfl), hdist (.inr (.inl ⟨_, rfl⟩))⟩
    have h₀ := (hends hc₀).1
    rw [dinf_comm] at h₀
    exact hU (κ, z) (mem_bondsIn.2
      ⟨hD z₀ (hF' hz₀).1 _
        ((dinf_triangle _ x _).trans ((add_le_add (hends hc).1 h₀).trans (by omega))),
        hD z₀ (hF' hz₀).1 _
        ((dinf_triangle _ x _).trans ((add_le_add (hends hc).2 h₀).trans (by omega)))⟩)
  have hcoarse : hessBil (a * (2 * h + 1 : ℕ)) (Qstep h m k j U F) (Qstep h m k j U A) W =
      hessBil (a * (2 * h + 1 : ℕ)) (Qstep h m k j U' F) (Qstep h m k j U' A) W' := by
    rw [hessBil_comm, hessBil_comm _ (Qstep h m k j U' F)]
    refine hessBil_congr _ fun μ ν y hlt ↦ or_iff_not_imp_left.2 fun hne ↦ ?_
    have hY : boxR (up h m k j y) (loD h) (hiD h μ ν) ⊆ Y := by
      by_contra hY
      refine hne fun κ z hc ↦ ?_
      obtain ⟨h₀, h₁⟩ := regB_subset_boxR_of_contains hj hlt.ne hc
      have hz (ρ w) (hw : BoxBond (up h m k j z) h κ ρ w) : F ρ w = 0 := by
        by_contra hw₀
        exact hY (hbox (mem_of_inBoxB_up hj h₀ h₁ hw.1) (hF' hw₀).1)
      exact ⟨Qstep_apply_eq_zero hj U hz, Qstep_apply_eq_zero hj U' hz⟩
    intro κ z hc
    obtain ⟨h₀, h₁⟩ := regB_subset_boxR_of_contains hj hlt.ne hc
    exact ⟨Qstep_congr_of_regB hj hU (h₀.trans hY) (h₁.trans hY) A,
      Qstep_congr_of_regB hj hU (h₀.trans hY) (h₁.trans hY) F, hW κ z (h₀.trans hY) (h₁.trans hY)⟩
  have hgrad (q : Fin 4 × Fin 4) : gradU a U F q = gradU a U' F q := by
    funext z
    change a⁻¹ • (Ad _ _ - _) = a⁻¹ • (Ad _ _ - _)
    by_cases hz : F q.2 (z + unit _ q.1) = 0
    · rw [hz, BlockAverageTransports.Ad_zero, BlockAverageTransports.Ad_zero]
    · have hzD := (hF' hz).1
      rw [hU (q.1, z) (mem_bondsIn.2 ⟨hD _ hzD _ ((dinf_self_add_unit z q.1).trans (by omega)),
        hD _ hzD _ (by simp)⟩)]
  rw [hcoarse, hfine, pairForm1_apply]
  simp only [hgrad]
  exact hessBil_defect_on_eq hj ha U' W' A Y F fun μ s hs κ ν y _ hsR ↦ hbox hsR.1 (hF' hs).1

/-! ### The source of the cut plaquettes -/

/-- The transposed average at a bond reads the field in the boxes which contain the bond
(the duality of Supplement `lem:average-square`). -/
theorem QstepT_apply_congr_of_eqOnBondsIn (hj : j < k) (hU : EqOnBondsIn Y U U')
    (Z : Form1 N (nn h m k (j + 1))) {μ : Fin 4} {x : Site (nn h m k j)}
    (hx : ∀ z, dinf z x ≤ 4 * h + 1 → z ∈ Y) :
    QstepT h m k j U Z μ x = QstepT h m k j U' Z μ x := by
  refine stepTranspose_apply_congr _ (fun X ↦ funext fun κ ↦ funext fun y ↦ ?_) Z
  by_cases hb : BoxBond (up h m k j y) h κ μ x
  · have hbox : boxR (up h m k j y) (loD h) (hiD h κ κ) ⊆ Y := fun z hz ↦
      hx z (dinf_le_four_mul_add_one_of_mem_plaqBox hz (mem_boxR_of_boxBond hb).1)
    exact Qstep_congr_of_regB hj hU ((regB_subset_boxR _ κ).trans hbox)
      (cPlus_up hj y κ ▸ (regB_cPlus_subset_boxR _ κ).trans hbox) _
  · have hz (ρ z) (hz : BoxBond (up h m k j y) h κ ρ z) : single1 μ x X ρ z = 0 :=
      (single1_apply ..).trans (ite_eq_right fun ⟨hρ, hz₀⟩ ↦ hb (hρ ▸ hz₀ ▸ hz))
    rw [Qstep_apply_eq_zero hj U hz, Qstep_apply_eq_zero hj U' hz]

/-- **The source of the cut plaquettes vanishes away from the boundary** (Supplement
`prop:form-defect`), at a site all of whose neighbouring coarse sites belong to the domain `P`. -/
theorem QstepT_cutHessianSource_eq_zero [NeZero N] (hj : j < k) {b : ℂ} (hb : b ≠ 0)
    {P : Site (nn h m k (j + 1)) → Prop} {B : Form1 N (nn h m k (j + 1))} {μ : Fin 4}
    {x : Site (nn h m k j)} (hP : ∀ y, dinf (up h m k j y) x ≤ 4 * h + 1 → P y) :
    QstepT h m k j U (cutHessianSource b W P B) μ x = 0 := by
  rw [QstepT_apply_congr hj U (Z' := 0) fun κ y hy ↦ ?_, map_zero, Pi.zero_apply, Pi.zero_apply]
  refine cutHessianSource_eq_zero hb (two_le_nn h m k _) fun μ' ν' y' hlt hc ↦ ?_
  obtain ⟨h₀, h₁⟩ := regB_subset_boxR_of_contains hj hlt.ne hc
  have hx := mem_of_inBoxB_up hj h₀ h₁ hy.1
  have hcorner {z : Site (nn h m k (j + 1))}
      (hz : RegB (up h m k j z) h ⊆ boxR (up h m k j y') (loD h) (hiD h μ' ν')) : P z :=
    hP z (dinf_le_four_mul_add_one_of_mem_plaqBox
      (hz ⟨0, AxialReference.inM_zero h, (ofs_zero _).symm⟩) hx)
  obtain ⟨c₀, c₁, c₂, c₃⟩ := regB_corners_subset_boxR hj hlt.ne y'
  exact ⟨hcorner c₀, hcorner c₁, hcorner c₂, hcorner c₃⟩

variable (N h) in
/-- **The source of the cut plaquettes is bounded** (Supplement `prop:form-defect`, from Core
`eq:hessian`): at a site `x` whose `2L - 1` neighbourhood lies in the region `Y` on which the
field is small, it is at most `C ω |a|⁻² M`, with `M` a bound of `A` on this neighbourhood. The
numbers `c > 0` and `C` depend on `N` and `h` only, and not on the domain `P` of the cut. -/
theorem IsUnitaryExtension.exists_norm_cutSource_le [NeZero N] :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ} (_ : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {U U' : Config N (nn h m k j)} {W W' : Config N (nn h m k (j + 1))}
        {Y : Finset (Site (nn h m k j))} {ω : ℝ}, IsUnitaryExtension U U' W W' Y ω →
      0 ≤ ω → ω ≤ c →
      ∀ (P : Site (nn h m k (j + 1)) → Prop) {A : Form1 N (nn h m k j)} {μ : Fin 4}
        {x : Site (nn h m k j)} {a : ℂ} {M : ℝ}, a ≠ 0 →
      (∀ z, dinf z x ≤ 4 * h + 1 → z ∈ Y) → (∀ ρ z, dinf z x ≤ 4 * h + 1 → ‖A ρ z‖ ≤ M) →
      ‖QstepT h m k j U (cutHessianSource (a * (2 * h + 1 : ℕ)) W P (Qstep h m k j U A)) μ x‖ ≤
        C * ω * ‖a‖⁻¹ ^ 2 * M := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  obtain ⟨c₁, hc₁, hplaq⟩ := exists_realPlaquetteBounds_of_Mcfg N h
  obtain ⟨c₂, C₂, hc₂, hC₂, hQ⟩ := exists_norm_Qstep_apply_le N h
  obtain ⟨c₃, C₃, hc₃, hC₃, hQT⟩ := exists_norm_QstepT_apply_le N h
  set L : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hL
  have hL₁ : 1 ≤ L := by
    rw [hL]
    exact_mod_cast Nat.succ_pos (2 * h)
  set K : ℝ := Real.sqrt N * (2 * L ^ 2) with hK
  have hK₀ : 0 < K := by positivity
  refine ⟨min (min c₁ (1 / (2 * K))) (min c₂ c₃), C₃ * (252 * N * K * C₂), by positivity,
    by positivity, ?_⟩
  intro m k j hj hn U U' W W' Y ω ⟨hU, hU', hW', hP, hW, hM'⟩ hω hωc P A μ x a M ha hx hA
  simp only [le_min_iff] at hωc
  obtain ⟨⟨hω₁, hω₀⟩, hω₂, hω₃⟩ := hωc
  have hM : 0 ≤ M := (norm_nonneg _).trans (hA μ x (by simp))
  have hKω : K * ω ≤ 1 / 2 := by
    have := (le_div_iff₀ (by positivity)).1 hω₀
    linarith
  rw [QstepT_apply_congr_of_eqOnBondsIn hj hU _ hx]
  -- the boxes of the plaquettes which contain the bond lie in `Y`
  have hbox {μ' ν' : Fin 4} {y : Site (nn h m k (j + 1))}
      (hy : x ∈ boxR (up h m k j y) (loD h) (hiD h μ' ν')) :
      boxR (up h m k j y) (loD h) (hiD h μ' ν') ⊆ Y := fun z hz ↦
    hx z (dinf_le_four_mul_add_one_of_mem_plaqBox hz hy)
  have hsource (κ y) (hb : BoxBond (up h m k j y) h κ μ x) :
      ‖cutHessianSource (a * (2 * h + 1 : ℕ)) W P (Qstep h m k j U A) κ y‖ ≤
        252 * N * K * C₂ * ω * ‖a‖⁻¹ ^ 2 * M := by
    have hmem {μ' ν' : Fin 4} {y'} (hlt : μ' < ν') (hc : Contains μ' ν' y' κ y) :
        x ∈ boxR (up h m k j y') (loD h) (hiD h μ' ν') := by
      obtain ⟨h₀, h₁⟩ := regB_subset_boxR_of_contains hj hlt.ne hc
      exact mem_of_inBoxB_up hj h₀ h₁ hb.1
    have hWW {μ' ν' : Fin 4} {y'} (hlt : μ' < ν') (hc : Contains μ' ν' y' κ y) {σ w}
        (hσ : Contains μ' ν' y' σ w) : W σ w = W' σ w := by
      obtain ⟨h₀, h₁⟩ := regB_subset_boxR_of_contains hj hlt.ne hσ
      exact hW σ w (h₀.trans (hbox (hmem hlt hc))) (h₁.trans (hbox (hmem hlt hc)))
    have hQA {μ' ν' : Fin 4} {y'} (hlt : μ' < ν') (hc : Contains μ' ν' y' κ y) {σ w}
        (hσ : Contains μ' ν' y' σ w) : ‖Qstep h m k j U A σ w‖ ≤ C₂ * M := by
      obtain ⟨h₀, h₁⟩ := regB_subset_boxR_of_contains hj hlt.ne hσ
      have hY := hbox (hmem hlt hc)
      rw [Qstep_congr_of_regB hj hU (h₀.trans hY) (h₁.trans hY)]
      refine hQ hn hU' hω hω₂ hM (hP.mono (fun z hz ↦ hY (mem_of_inBoxB_up hj h₀ h₁
        (bm_or_bp_of_mem_boxR (by omega) hz))) le_rfl) fun ρ z hz ↦ hA ρ z ?_
      exact dinf_le_four_mul_add_one_of_mem_plaqBox (mem_of_inBoxB_up hj h₀ h₁ hz.1) (hmem hlt hc)
    have hb₀ : a * ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := mul_ne_zero ha
      (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
    refine (norm_cutHessianSource_le hb₀ (two_le_nn h m k _) (m₀ := C₂ * M) (ω := K * ω)
      (by positivity) (by positivity) hKω (fun μ' ν' y' hlt hc _ ↦ ⟨?_, fun X ↦ ?_⟩)
      fun μ' ν' y' hlt hc _ ↦ ⟨hQA hlt hc (.inl ⟨rfl, .inl rfl⟩), hQA hlt hc (.inr ⟨rfl, .inl rfl⟩),
        hQA hlt hc (.inl ⟨rfl, .inr rfl⟩), hQA hlt hc (.inr ⟨rfl, .inr rfl⟩)⟩).trans ?_
    · have e : plaq W μ' ν' y' = plaq W' μ' ν' y' := by
        rw [plaq_eq, plaq_eq, hWW hlt hc (.inl ⟨rfl, .inl rfl⟩), hWW hlt hc (.inr ⟨rfl, .inl rfl⟩),
          hWW hlt hc (.inl ⟨rfl, .inr rfl⟩), hWW hlt hc (.inr ⟨rfl, .inr rfl⟩)]
      have hm := hmem hlt hc
      rw [e]
      refine (opNorm_le_sqrt_mul_hs _).trans ((mul_le_mul_of_nonneg_left (hplaq hj hn hU' hω hω₁ hP
        hM' x μ' ν' y' hlt.ne (mem_plaqReaders hj hlt.ne hm) hm
        (hbox hm)).2.2 (Real.sqrt_nonneg _)).trans_eq ?_)
      rw [hK]
      ring
    · rw [hWW hlt hc (.inl ⟨rfl, .inl rfl⟩), hWW hlt hc (.inr ⟨rfl, .inr rfl⟩),
        SupportCont.opNorm_Ad_unitary (hW' _ _), SupportCont.opNorm_Ad_unitary (hW' _ _)]
      have := norm_nonneg X
      constructor <;> linarith
    · have hinv : (‖a * ((2 * h + 1 : ℕ) : ℂ)‖ ^ 2)⁻¹ ≤ ‖a‖⁻¹ ^ 2 := by
        rw [norm_mul, Complex.norm_natCast, ← inv_pow, mul_inv]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hL₁)) 2
      calc _ ≤ 252 * N * ‖a‖⁻¹ ^ 2 * (K * ω) * (C₂ * M) := by gcongr
        _ = _ := by ring
  refine (hQT hj hn hU' hω hω₃ (by positivity) fun κ y hb ↦
    ⟨hP.mono (hbox (mem_boxR_of_boxBond hb).1) le_rfl, hsource κ y hb⟩).trans_eq ?_
  ring

variable (N h) in
/-- **The sources of the curvature part at one site** (Supplement `prop:form-defect`, from
`lem:curvature-term` and Core `eq:hessian`), with a weight `w` and the spacing `L^n a` of the shell
of the site. The plaquettes are at most `6 α L^(-2i)` with `n ≤ i + 1`, and the weight dominates
this number times `L^(n-1)/6`. The form is read within `2L - 1` fine steps. On the shells of the
boundary, `n ≤ 1`, the weight is one. On the others the blocks near `x` belong to the domain `P` of
the cut. The number `C` depends on `N` and `h` only. -/
theorem IsUnitaryExtension.exists_norm_add_mul_norm_le [NeZero N] (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ} (hj : j < k), 2 ≤ m + (k - j) →
      4 * h + 4 ≤ nn h m k j →
      ∀ {U U' : Config N (nn h m k j)} {W W' : Config N (nn h m k (j + 1))}
        {Y : Finset (Site (nn h m k j))} {α : ℝ} {i : ℕ}, 0 ≤ α → α ≤ c →
      IsUnitaryExtension U U' W W' Y (6 * α / (((2 * h + 1 : ℕ) : ℝ) ^ i) ^ 2) →
      ∀ (P : Site (nn h m k (j + 1)) → Prop) {A : Form1 N (nn h m k j)} {x : Site (nn h m k j)}
        {a M w : ℝ} {n : ℕ}, 0 < a → n ≤ i + 1 → 0 ≤ w →
      6 * α / (((2 * h + 1 : ℕ) : ℝ) ^ i) ^ 2 * ((2 * h + 1 : ℕ) : ℝ) ^ n ≤
        6 * (2 * h + 1 : ℕ) * w →
      (∀ z, dinf z x ≤ 4 * h + 2 → z ∈ Y) →
      (∀ ρ z, dinf z x ≤ 4 * h + 1 → ‖A ρ z‖ ≤ ((2 * h + 1 : ℕ) : ℝ) ^ n * a * M) →
      (∀ q z, dinf z x ≤ 4 * h + 1 → ‖gradU a U A q z‖ ≤ M) →
      (n ≤ 1 ∧ w = 1 ∨ ∀ y, dinf (up h m k j y) x ≤ 4 * h + 1 → P y) →
      ∀ μ ν ρ, ‖curvSource1On hj a U' W' A Y μ ν x‖ + ((2 * h + 1 : ℕ) : ℝ) ^ n * a *
        ‖curvSource0On hj a U' W' A Y ρ x + QstepT h m k j U
          (cutHessianSource (a * (2 * h + 1 : ℕ)) W P (Qstep h m k j U A)) ρ x‖ ≤ C * w * M := by
  obtain ⟨c₂, C₂, hc₂, hC₂, hcut⟩ := exists_norm_cutSource_le N h
  obtain ⟨c₃, C₃, hc₃, hC₃, hint⟩ := exists_curvatureTerm_sources N h hh
  set L : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hL
  have hL₁ : 1 ≤ L := by
    rw [hL]
    exact_mod_cast Nat.succ_pos (2 * h)
  refine ⟨min 1 (min c₃ (c₂ / 6)), 4 * C₃ * L ^ 2 + 6 * C₂ * L ^ 2, by positivity,
    by positivity, ?_⟩
  intro m k j hj hm hn U U' W W' Y α i hα hαc H P A x a M w n ha hni hw hωw hxY hA hP hcase μ ν ρ
  simp only [le_min_iff] at hαc
  obtain ⟨hα₁, hα₃, hα₂⟩ := hαc
  set ω : ℝ := 6 * α / (L ^ i) ^ 2 with hω
  have hω₀ : 0 ≤ ω := by positivity
  have hω₆ : ω ≤ 6 * α := div_le_self (by positivity) (one_le_pow₀ (one_le_pow₀ hL₁))
  have hM : 0 ≤ M := (norm_nonneg _).trans (hP (μ, ν) x (by simp))
  have hLn : 1 ≤ L ^ n := one_le_pow₀ hL₁
  -- the interior sources
  have hgrad (q z) (hz : dinf z x ≤ 4 * h + 1) : ‖gradU a U' A q z‖ ≤ M := by
    have hz' : dinf (z + unit _ q.1) x ≤ 4 * h + 2 :=
      (dinf_triangle _ z x).trans ((add_le_add ((dinf_comm _ _).trans_le
        (dinf_self_add_unit z q.1)) hz).trans (by omega))
    have e : gradU a U A q z = gradU a U' A q z :=
      Dfw_congr _ H.eqOn q.1 (A q.2) (hxY z (by omega)) (hxY _ hz')
    rw [← e]
    exact hP q z hz
  have hinterior (ρ) := (hint hj hm H.isGaugeField H.isGaugeField_coarse (a := a) (J := L ^ i * a)
    (ℓ := L ^ n * a) (α := α) (M := L ^ n * a * M) (P := M) (Ω := Y) (s := x) (B := A) ha
    (le_mul_of_one_le_left ha.le (one_le_pow₀ hL₁)) (le_mul_of_one_le_left ha.le hLn)
    (by
      rw [← mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL₁ hni) ha.le)
    hα hα₃ (by positivity) hM (H.plaqBound.mono subset_rfl (le_of_eq (by
      rw [hω]
      field_simp))) H.average hA hgrad μ ρ).trans (b := _) (c := 2 * C₃ * L ^ 2 * w * M) (by
    have e : C₃ * (α * (L * a * (L ^ n * a) / (L ^ i * a) ^ 2)) *
        (M + (L ^ n * a)⁻¹ * (L ^ n * a * M)) = C₃ * L * (ω * L ^ n) * M / 3 := by
      rw [hω]
      field_simp
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hωw
      (by positivity : 0 ≤ C₃ * L)) hM
    linarith)
  -- the source of the cut
  have hcutb : L ^ n * a * ‖QstepT h m k j U
      (cutHessianSource (a * (2 * h + 1 : ℕ)) W P (Qstep h m k j U A)) ρ x‖ ≤
      6 * C₂ * L ^ 2 * w * M := by
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    rcases hcase with ⟨hn₁, rfl⟩ | hD
    · have hb := hcut hj hn H hω₀ (by linarith) P (μ := ρ) ha' (fun z hz ↦ hxY z (by omega)) hA
      rw [Complex.norm_real, Real.norm_of_nonneg ha.le] at hb
      calc _ ≤ L ^ n * a * (C₂ * ω * a⁻¹ ^ 2 * (L ^ n * a * M)) := by gcongr
        _ = C₂ * ω * (L ^ n) ^ 2 * M := by field_simp
        _ ≤ C₂ * 6 * (L ^ 1) ^ 2 * M := by
            gcongr
            linarith
        _ = _ := by ring
    · rw [QstepT_cutHessianSource_eq_zero hj
        (mul_ne_zero ha' (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))) hD, norm_zero, mul_zero]
      positivity
  have h₁ := (le_add_of_nonneg_right (by positivity)).trans (hinterior ν)
  have h₂ := (le_add_of_nonneg_left (norm_nonneg _)).trans (hinterior ρ)
  have h₃ := mul_le_mul_of_nonneg_left (norm_add_le (curvSource0On hj a U' W' A Y ρ x)
    (QstepT h m k j U (cutHessianSource (a * (2 * h + 1 : ℕ)) W P (Qstep h m k j U A)) ρ x))
    (by positivity : 0 ≤ L ^ n * a)
  rw [mul_add] at h₃
  refine (add_le_add h₁ (h₃.trans (add_le_add h₂ hcutb))).trans_eq ?_
  ring

end MultiscaleAverages

/-- The source of the cut plaquettes depends on the lattice only through its size (Supplement
`prop:form-defect`). -/
theorem cutHessianSource_cast {n n' : ℕ} [NeZero n] [NeZero n'] (e : n = n') (b : ℂ)
    (W : Config N n) (P : Site n' → Prop) (B : Form1 N n) :
    Form1.cast e.symm (cutHessianSource b (W.cast e) P (Form1.cast e B)) =
      cutHessianSource b W (fun z ↦ P (z.cast e)) B := by
  subst e
  rfl

/-- **The action pairing of a test reads the sources next to its support** (Supplement
`prop:form-defect`): the sources may be changed at the sites which are neither in `D` nor before a
site of `D`. -/
theorem sum_pair0_gradU_add_pairForm1_congr {n : ℕ} [NeZero n] {D E : Set (Site n)}
    {F : Form1 N n} (hF : F ∈ Form1.supportedOn (· ∈ D)) (a : ℂ) (U : Config N n)
    (hE : ∀ x, x ∈ D ∨ (∃ κ, x + unit n κ ∈ D) → x ∈ E) {t t' : Form2 N n} {v v' : Form1 N n}
    (ht : ∀ μ ν, ∀ x ∈ E, t μ ν x = t' μ ν x) (hv : ∀ μ, ∀ x ∈ E, v μ x = v' μ x) :
    (∑ μ, ∑ ν, pair0 a (gradU a U F (μ, ν)) (t μ ν)) + pairForm1 a F v =
      (∑ μ, ∑ ν, pair0 a (gradU a U F (μ, ν)) (t' μ ν)) + pairForm1 a F v' := by
  have h₀ {κ w} (hw : w ∉ D) : F κ w = 0 :=
    Form1.mem_supportedOn_iff_forall.1 hF _ _ fun hb ↦ hw hb.1
  refine congrArg₂ _ ?_ ?_
  · refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ E
    · rw [ht μ ν x hx]
    · have h : gradU a U F (μ, ν) x = 0 := by
        change a⁻¹ • (Ad _ _ - _) = 0
        rw [h₀ fun h ↦ hx (hE x (.inl h)), h₀ fun h ↦ hx (hE x (.inr ⟨_, h⟩)),
          BlockAverageTransports.Ad_zero, sub_zero, smul_zero]
      rw [h, zero_mul, zero_mul]
  · rw [← Form1.mem_supportedOn_iff.1 hF, MultiscaleAverages.pairForm1_restrict,
      MultiscaleAverages.pairForm1_restrict]
    exact congrArg _ (Form1.restrictOn_eq_restrictOn_iff.2 fun b hb ↦ hv b.1 b.2 (hE _ (.inl hb.1)))

namespace Lattices.SeqDom.IsLocalShift

open SequenceAverages SequenceOperators MultiscaleAverages SFBounds WalkLocal

variable {S : SeqDom} (s : S.IsLocalShift)

local notation "D₁" => Site.cast (nn_succ_succ (hS S) S.mT S.k 0) ⁻¹' s.dir

/-- The source of the cut plaquettes of Supplement `prop:form-defect`, with both lattices in the
numbering of run B. -/
theorem cutCurvatureSource_eq (U : Config N (SequenceAverages.N0 s.fine))
    (A : Form1 N (SequenceAverages.N0 s.fine)) :
    s.cutCurvatureSource U A = QstepT (hS S) S.mT (S.k + 1) 0 U
      (cutHessianSource (aC s.fine * (2 * hS S + 1 : ℕ))
        (Mcfg (hS S) S.mT (S.k + 1) (fun _ ↦ True) logM 0 U) (· ∈ D₁)
        (Qstep (hS S) S.mT (S.k + 1) 0 U A)) := by
  rw [cutCurvatureSource, s.aC_eq_mul_aC_fine, mul_comm]
  exact congrArg _ (cutHessianSource_cast (nn_succ_succ (hS S) S.mT S.k 0) _ _ (· ∈ s.dir) _)

/-- **The identity of the curvature part** (Supplement `prop:form-defect`, from
`lem:curvature-term`), for a unitary extension of the field and a test with values in `𝔤ᶜ` carried
by `D`: the sources are those of `lem:curvature-term` at the extension and the source of the cut
plaquettes. They may be changed at the sites which are not next to `D`. That the cut average of the
test has its values in `𝔤ᶜ` is assumed here (it follows from `exists_pos_restrictQ_mem_lieC` for
a small field). -/
theorem curvaturePart_eq_sources [NeZero N] (hh : 1 ≤ hS S) {G : GaugeGroup N} (hG : G.LieInput)
    {U U' : Config N (SequenceAverages.N0 s.fine)} {W' : Config N (nn (hS S) S.mT (S.k + 1) 1)}
    {Y : Finset (Site (SequenceAverages.N0 s.fine))} {ω : ℝ}
    {D E : Set (Site (SequenceAverages.N0 s.fine))}
    (H : IsUnitaryExtension (h := hS S) (m := S.mT) (k := S.k + 1) (j := 0) U U'
      (Mcfg (hS S) S.mT (S.k + 1) (fun _ ↦ True) logM 0 U) W' Y ω)
    (hD : ∀ x ∈ D, ∀ z, dinf z x ≤ 4 * hS S + 1 → z ∈ Y)
    (hE : ∀ x, x ∈ D ∨ (∃ κ, x + unit _ κ ∈ D) → x ∈ E)
    {t : Form2 N (SequenceAverages.N0 s.fine)} {v A F : Form1 N (SequenceAverages.N0 s.fine)}
    (ht : ∀ μ ν, ∀ x ∈ E, t μ ν x = curvSource1On (h := hS S) (m := S.mT) (j := 0)
      (Nat.succ_pos S.k) (aC s.fine) U' W' A
      (Y : Set (Site (SequenceAverages.N0 s.fine))) μ ν x)
    (hv : ∀ μ, ∀ x ∈ E, v μ x = curvSource0On (h := hS S) (m := S.mT) (j := 0)
      (Nat.succ_pos S.k) (aC s.fine) U' W' A
      (Y : Set (Site (SequenceAverages.N0 s.fine))) μ x + s.cutCurvatureSource U A μ x)
    (hF : F ∈ Form1.supportedOn (· ∈ D)) (hFG : ∀ μ x, F μ x ∈ G.lieC)
    (hQF : ∀ μ x, s.restrictQ U F μ x ∈ G.lieC) :
    s.curvaturePart U hG F A =
      (∑ μ, ∑ ν, pair0 (aC s.fine) (gradU (aC s.fine) U F (μ, ν)) (t μ ν)) +
        pairForm1 (aC s.fine) F v := by
  rw [s.curvaturePart_eq_add_cut U hG F A hFG hQF]
  refine (congrArg (· + _) (H.hessBil_defect_eq hh (Nat.succ_pos S.k) (aC_ne s.fine) hD hF A)).trans
    ((add_assoc _ _ _).trans ((congrArg _ (map_add _ _ _).symm).trans ?_))
  exact sum_pair0_gradU_add_pairForm1_congr hF (aC s.fine) U hE
    (fun μ ν x hx ↦ (ht μ ν x hx).symm) fun μ x hx ↦ (hv μ x hx).symm

open scoped Classical in
variable (N) in
/-- **The sources of the curvature part** (Supplement `prop:form-defect`) on a local shift whose
field is small within ten spacings of the last layer around the first domain of run B and within
`2L + 1` fine steps of the Dirichlet domain `D`. For every form `A` there are a gradient source `t`
and a value source `v` which represent the curvature part for all test forms on the bonds of `D`
with values in `𝔤ᶜ`. On the block of `y` they are at most `C ϖ M`, for any majorant `M` of `A` near
this block. The threshold `α` and the number `C` depend on `N` and `L = 2h + 1` only. -/
theorem exists_curvatureSources_of_margin [NeZero N] (h : ℕ) (hh : 4 ≤ h) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ (S : SeqDom), hS S = h →
      ∀ (s : S.IsLocalShift), (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT (S.k + 1) l) →
      S.L ≤ S.R * S.L ^ S.mM →
      ∀ (G : GaugeGroup N) (hG : G.LieInput) (j : ℕ)
        (Q D : Set (Site (SequenceAverages.N0 s.fine)))
        (U : Config N (SequenceAverages.N0 s.fine)), 1 ≤ j → SmallOn G s.fine j Q U α 0 →
      (∀ x, s.fine.toDomSeq.sc x ≤ j + 1) →
      (∀ t ∈ s.E, ∀ z, dist (s.fine.ef z) t ≤ 10 * sp S.L s.fine.k (j + 1) → z ∈ Q) →
      (∀ x ∈ D, ∀ z, dinf z x ≤ 2 * S.L + 1 → z ∈ Q) →
      ∀ A : Form1 N (SequenceAverages.N0 s.fine),
      ∃ (t : Form2 N (SequenceAverages.N0 s.fine)) (v : Form1 N (SequenceAverages.N0 s.fine)),
        (∀ F ∈ Form1.supportedOn (N := N) (· ∈ D), (∀ μ x, F μ x ∈ G.lieC) →
          s.curvaturePart U hG F A =
            (∑ μ, ∑ ν, pair0 (aC s.fine) (gradU (aC s.fine) U F (μ, ν)) (t μ ν)) +
              pairForm1 (aC s.fine) F v) ∧
        ∀ y ∈ detB s.fine.toDomSeq, ∀ M : ℝ, 0 ≤ M → IsShellMajorant s.fine U β A y M →
          ∀ x ∈ Blk s.fine.toDomSeq (s.fine.toDomSeq.sc y) y, ∀ μ ν ρ,
            ‖t μ ν x‖ + sp S.L s.fine.k (s.fine.toDomSeq.sc y) * ‖v ρ x‖ ≤
              C * shellWeight S.L β ((s.fine.toDomSeq.sc y : ℤ) - 1) * M := by
  obtain ⟨c₀, hc₀, hlie⟩ := exists_pos_restrictQ_mem_lieC N (2 * h + 1)
  obtain ⟨c₁, hc₁, hext⟩ := exists_isUnitaryExtension N h
  obtain ⟨c₂, C, hc₂, hC, hbound⟩ :=
    IsUnitaryExtension.exists_norm_add_mul_norm_le N h (by omega)
  refine ⟨min (min 1 c₂) (min (c₀ / 6) (c₁ / 6)), 1 + C, by positivity, by positivity, ?_⟩
  intro β hβ S hS' s hn hR G hG j Q D U hj hs hsc hQ hDQ A
  subst hS'
  set α := min (min 1 c₂) (min (c₀ / 6) (c₁ / 6)) with hαdef
  have hα : 0 < α := by positivity
  have hα₁ : α ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have hα₂ : α ≤ c₂ := (min_le_left ..).trans (min_le_right ..)
  have hα₀ : α ≤ c₀ / 6 := (min_le_right ..).trans (min_le_left ..)
  have hα₃ : α ≤ c₁ / 6 := (min_le_right ..).trans (min_le_right ..)
  have hSL : S.L = 2 * hS S + 1 := L_eq S
  have h₄₁ : 4 * hS S + 1 ≤ 8 * S.L := by omega
  have h₄₂ : 4 * hS S + 2 ≤ 2 * S.L := by omega
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hk : 0 < S.k + 1 := Nat.succ_pos _
  obtain ⟨U', Y, hYQ, H₀⟩ := s.exists_isCollarExtension hj (hα₁.trans one_le_two) hs hQ
  have hω₆ : 6 * α / ((S.L : ℝ) ^ j) ^ 2 ≤ 6 * α :=
    div_le_self (by positivity) (one_le_pow₀ (one_le_pow₀ hL₁))
  obtain ⟨W', H⟩ := hext (m := S.mT) (k := S.k + 1) (j := 0) hk H₀.eqOn H₀.isGaugeField
    (by positivity) (hω₆.trans (by linarith)) H₀.plaqBound
  -- the sources are cut to the sites next to `D`
  let E : Set (Site (SequenceAverages.N0 s.fine)) := {x | ∀ z, dinf z x ≤ 2 * S.L → z ∈ Y}
  refine ⟨fun μ ν x ↦ if x ∈ E then curvSource1On (h := hS S) (m := S.mT) (j := 0) hk
      (aC s.fine) U' W' A Y μ ν x else 0,
    fun μ x ↦ if x ∈ E then curvSource0On (h := hS S) (m := S.mT) (j := 0) hk (aC s.fine) U' W' A
      Y μ x + s.cutCurvatureSource U A μ x else 0, fun F hF hFG ↦ ?_, ?_⟩
  · refine s.curvaturePart_eq_sources (E := E) (by omega) hG H
      (fun x hx z hz ↦ (hYQ z).2 (hDQ x hx z (hz.trans (by omega)))) (fun x hx z hz ↦ ?_)
      (fun μ ν x hx ↦ ite_eq_left hx) (fun μ x hx ↦ ite_eq_left hx) hF hFG
      (hlie hG s hSL (hn 0) fun κ y hy₀ _ ↦ ?_)
    · rcases hx with hx | ⟨κ, hx⟩
      · exact (hYQ z).2 (hDQ x hx z (Nat.le_succ_of_le hz))
      · exact (hYQ z).2 (hDQ _ hx z ((dinf_triangle z x _).trans
          (add_le_add hz (dinf_self_add_unit x κ))))
    · have hbox : boxR (up (hS S) S.mT (S.k + 1) 0 y) (loD (hS S)) (hiD (hS S) κ κ) ⊆ Q :=
        fun z hz ↦ (hYQ z).1 (H₀.collar y hy₀ z ((dinf_le_of_mem_plaqBox_up hz).trans (by omega)))
      refine ⟨(hs.plaqBoundHS_of_le (c := 2) (by linarith)).mono hbox ?_, fun ρ z hz hz' ↦
        ⟨hs.apply_mem_carrier (hbox hz) (hbox hz'), hFG ρ z⟩⟩
      rw [show (2 : ℝ) + 2 * 2 = 6 by norm_num]
      exact hω₆.trans (by linarith)
  intro y hy M hM hA x hx μ ν ρ
  have hw₀ := shellWeight_nonneg (β := β) (n := (s.fine.toDomSeq.sc y : ℤ) - 1)
    (zero_le_one.trans hL₁)
  by_cases hxE : x ∈ E
  swap
  · simp only [ite_eq_right hxE, norm_zero, mul_zero, add_zero]
    positivity
  simp only [ite_eq_left hxE]
  have hread (z : Site (SequenceAverages.N0 s.fine)) (hz : dinf z x ≤ 4 * hS S + 1) :
      z ∈ shellSites s.fine y :=
    mem_shellSites_of_dinf s.fine hR hy hx (hz.trans (by change _ ≤ 2 * S.L; omega))
      (.inl (hz.trans_lt (by change _ < 2 * S.L; omega)))
  have hsp : sp S.L s.fine.k (s.fine.toDomSeq.sc y) =
      ((2 * hS S + 1 : ℕ) : ℝ) ^ s.fine.toDomSeq.sc y * a0 s.fine := by
    rw [← hSL]
    exact WalkFamilies.sp_eq_a0 (S := s.fine) _
  have hm : 2 ≤ S.mT + (S.k + 1 - 0) := by
    have := S.one_le_mT
    omega
  have hωw : 6 * α / (((2 * hS S + 1 : ℕ) : ℝ) ^ j) ^ 2 *
      ((2 * hS S + 1 : ℕ) : ℝ) ^ s.fine.toDomSeq.sc y ≤ 6 * (2 * hS S + 1 : ℕ) *
        shellWeight S.L β ((s.fine.toDomSeq.sc y : ℤ) - 1) := by
    rw [← hSL]
    refine mul_pow_le_shellWeight hL₁ hβ.2.le (hsc y) ?_
    gcongr
    linarith
  have hcase : s.fine.toDomSeq.sc y ≤ 1 ∧
      shellWeight S.L β ((s.fine.toDomSeq.sc y : ℤ) - 1) = 1 ∨
      ∀ w, dinf (up (hS S) S.mT (S.k + 1) 0 w) x ≤ 4 * hS S + 1 →
        w ∈ Site.cast (nn_succ_succ (hS S) S.mT S.k 0) ⁻¹' s.dir := by
    rcases Nat.lt_or_ge 1 (s.fine.toDomSeq.sc y) with hy₂ | hy₁
    · exact .inr fun w hw ↦ s.mem_cast_dir_of_dinf_up hh hR
        ((sc_of_mem_blk s.fine hy hx).symm ▸ hy₂) (hw.trans h₄₁)
    · exact .inl ⟨hy₁, shellWeight_of_nonpos (by omega)⟩
  rw [hSL] at H
  rw [hsp, s.cutCurvatureSource_eq U A]
  refine (hbound (m := S.mT) (k := S.k + 1) (j := 0) hk hm (hn 0) hα.le hα₂ H
    (· ∈ Site.cast (nn_succ_succ (hS S) S.mT S.k 0) ⁻¹' s.dir) (a0_pos s.fine) (hsc y) hw₀
    hωw (fun z hz ↦ hxE z (hz.trans h₄₂))
    (fun i z hz ↦ (hA.value i z (hread z hz)).trans_eq (congrArg (· * M) hsp))
    (fun q z hz ↦ hA.gradient q z (hread z hz)) hcase μ ν ρ).trans ?_
  gcongr
  linarith

end Lattices.SeqDom.IsLocalShift

end CoreLean
