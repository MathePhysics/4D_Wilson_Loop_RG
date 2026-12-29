module

public import CoreLean.WilsonLoop.Core.ConstraintFirstOrder
public import CoreLean.WilsonLoop.Core.SupportBackgroundField

/-!
# The averages of the first-order move of the background field

Let `φ` be the background field on a support at a base `(V₀, U₀)`, as a function of the rows `B` of the data `e^{iB}V₀`. The averages `Q(U₀) Dφ(0)[b]` on the bonds of the layers
are the first order of the constraint field. If the data `V₀` are near `1` they are therefore `a_c⁻¹(b(c) - Y(c₋) + Y(c₊))` up to `O(ε‖b‖)`, with the means `Y` of the path sums of
`b` (Core, `thm:background-field`(i), and the step (4) of the proof of `lem:box-shells-action`).

* `eventually_principalConstraintField_eq`: the two forms of the constraint field agree for small rows.
* `CoreLean.RetainedVariational.exists_norm_Qseq_fderiv_sub_le`: the averages of the first-order move.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex SequenceAverages MultiscaleAverages RetainedGauge RetainedVariational
open AverageHolo RelativeAverage AxialReference BlockPaths LatticePaths BlockHolonomies RetainedSmallField

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
theorem retainedBackgroundMovedData_zero_smul {S : SeqDom} (V₀ : LBond S → GLN) (b : LBond S → Mat) : retainedBackgroundMovedData V₀ ((0 : ℝ) • b) = V₀ := by
  funext c; simp [retainedBackgroundMovedData]

theorem eventually_principalConstraintFactor_eq (S : SeqDom) (hmT : 2 ≤ S.mT) {ε : ℝ} (h0 : 0 ≤ ε) (hε : ε ≤ blockTransportRadius (hS S) / 256) {V₀ : LBond S → GLN} {j : ℕ}
    {p : Tor (ellT S.L S.mT)} (hV : IsNearOneAt S V₀ ε j p) (b : LBond S → Mat) :
    ∀ᶠ t : ℝ in 𝓝 0, principalConstraintFactor S V₀ (retainedBackgroundMovedData V₀ (t • b)) j p = constraintFactor S .mean (retainedBackgroundMovedData V₀ (t • b)) V₀ j p := by
  rcases j with _ | n
  · exact Eventually.of_forall fun t => rfl
  by_cases hp : p ∈ S.Ω (n + 1)
  · exact Eventually.of_forall fun t => by simp [principalConstraintFactor, constraintFactor, hp]
  have h1 : ∀ x : Pts (hS S), ∀ᶠ t : ℝ in 𝓝 0, ‖((trans (moveC (layerConfig S V₀ n) (t • rowForm S b n)) (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x *
      (trans (layerConfig S V₀ n) (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x)⁻¹ : GLN) : Mat) - 1‖ < 1 := fun x => by
    obtain ⟨D, hD, -, -⟩ := hasDerivAt_transport_quot ((level_size_all S hmT n).trans' (by omega)) h0 hε (hV hp) (rowForm S b n) x
    refine (hD.continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const ?_
    simp
  filter_upwards [eventually_all.2 h1] with t ht
  refine principalConstraintFactor_eq_of_ratios S _ V₀ n p fun x => ?_
  simp only [blockTransport, layerConfig_movedData]
  exact ht x

/-- **The two forms of the constraint field agree for small rows** at data near `1`. -/
theorem eventually_principalConstraintField_eq (S : SeqDom) (hmT : 2 ≤ S.mT) {ε : ℝ} (h0 : 0 ≤ ε) (hε : ε ≤ blockTransportRadius (hS S) / 256) {V₀ : LBond S → GLN}
    {c : LBond S} (hV₁ : IsNearOneAt S V₀ ε c.scale c.val.2.1) (hV₂ : IsNearOneAt S V₀ ε c.scale (S.bend c.scale c.val.2.1 c.val.2.2)) (b : LBond S → Mat) :
    ∀ᶠ t : ℝ in 𝓝 0, principalConstraintField S (retainedBackgroundMovedData V₀ (t • b)) V₀ c = constraintField S .mean (retainedBackgroundMovedData V₀ (t • b)) V₀ c := by
  obtain ⟨h₁, D₁, -, hD₁, -, -⟩ := exists_hasDerivAt_constraintFactor S hmT h0 hε hV₁ b
  obtain ⟨h₂, D₂, hD₂, -, -, -⟩ := exists_hasDerivAt_constraintFactor S hmT h0 hε hV₂ b
  have hE : ContinuousAt (fun t : ℝ => (retainedBackgroundMovedData V₀ (t • b) c : Mat)) 0 := by
    simp only [retainedBackgroundMovedData, Units.val_mul, expU_val]
    have h1 : Continuous fun t : ℝ => Complex.I • (t • b) c := (continuous_id.smul continuous_const).const_smul Complex.I
    exact (((NormedSpace.exp_analytic (𝕂 := ℂ) _).continuousAt.comp (f := fun t : ℝ => Complex.I • (t • b) c) h1.continuousAt).mul continuousAt_const)
  have hQ : ContinuousAt (fun t : ℝ => (((constraintFactor S .mean (retainedBackgroundMovedData V₀ (t • b)) V₀ c.scale c.val.2.1)⁻¹ : GLN) : Mat) *
      (retainedBackgroundMovedData V₀ (t • b) c : Mat) * (constraintFactor S .mean (retainedBackgroundMovedData V₀ (t • b)) V₀ c.scale (S.bend c.scale c.val.2.1 c.val.2.2) : Mat) *
      (((V₀ c)⁻¹ : GLN) : Mat) - 1) 0 :=
    (((hD₁.continuousAt.mul hE).mul hD₂.continuousAt).mul continuousAt_const).sub continuousAt_const
  have hnear := hQ.norm.eventually_lt (continuousAt_const (y := (1 : ℝ))) (by
    rw [retainedBackgroundMovedData_zero_smul, h₁, h₂]
    simp)
  filter_upwards [eventually_principalConstraintFactor_eq S hmT h0 hε hV₁ b, eventually_principalConstraintFactor_eq S hmT h0 hε hV₂ b, hnear] with t h1 h2 h3
  refine principalConstraintField_eq_on_chart S _ V₀ c h1 h2 ?_
  simpa only [constraintQuotientWithFactor, Units.val_mul] using h3

end CoreLean.WilsonLoop

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages RetainedGauge PairConcrete WalkLocal WilsonLoop SequenceOperators BlockFormDirichlet SFBounds LatticePaths LayerBump

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ))

/-- **The averages of the first-order move of the background field** (Core, `thm:background-field`(i), and the step (4) of the proof of `lem:box-shells-action`): there is a number
`ε₀ > 0`, depending on `L` and `G` only, with the following property. Let `U₀` be a field with values in `G` with plaquettes of at most `α(a₀/a_j)²` in `Ω_j` on the support `ΩD`,
`L²α ≤ ε₀`, and let `φ` be a Landau family at the base `(V₀, U₀)`. If the data `V₀` are within `ε` of `1` at a bond `c` of the layers in the support and in the blocks which its
factors read, then for rows `b` of `𝔤` the average of `Dφ(0)[b]` at `c` is `a_c⁻¹(b(c) - Y(c₋) + Y(c₊))` up to `O(ε‖b‖)`. -/
theorem exists_norm_Qseq_fderiv_sub_le (hG : G.LieInput) (hGc : IsClosed G.mats) {L : ℕ} (hL : 3 ≤ L) :
    ∃ ε₀ > 0, ∀ S : SeqDom, S.L = L → 2 ≤ S.mT → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.IsWide ΩD →
      ∀ U₀ : Config N (SequenceAverages.N0 S), LatticeKappa.IsGField G U₀ →
      ∀ α : ℝ, 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ ε₀ →
      (∀ j ≤ S.k, ∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' ΩD ∩ S.ef ⁻¹' S.Ω j) μ ν x → hs ((plaq U₀ μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j) ^ 2) →
      ∀ (V₀ : LBond S → Matˣ) (r B₆ : ℝ) (φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)), 0 < r → IsLandauFamilyOn S hG ΩD V₀ U₀ r B₆ φ →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ blockTransportRadius (hS S) / 256 →
      ∀ c ∈ retainedLayerBonds S ΩD, ‖(V₀ c : Mat) - 1‖ ≤ ε → IsNearOneAt S V₀ ε c.scale c.val.2.1 → IsNearOneAt S V₀ ε c.scale (S.bend c.scale c.val.2.1 c.val.2.2) →
      ∀ b : LBond S → Mat, (∀ c, b c ∈ G.lie) →
      ‖(c.ac : ℂ) • Qseq S (fun _ ↦ True) logM U₀ (fderiv ℂ φ 0 b) c -
          (b c - rowMean S b c.scale c.val.2.1 + rowMean S b c.scale (S.bend c.scale c.val.2.1 c.val.2.2))‖ ≤
        51000 / blockTransportRadius (hS S) ^ 2 * ε * ‖b‖ := by
  classical
  obtain ⟨ε₀, hε₀, hRows⟩ := retained_relativeAverage_rows_at_zero_of_row_plaquettes G hGc ((L - 1) / 2) (by omega)
  refine ⟨ε₀, hε₀, ?_⟩
  intro S hSL hmT hRM ΩD hWide U₀ hU₀ α hα hαε hP V₀ r B₆ φ hr hφ ε h0 hε c hc hV hV₁ hV₂ b hb
  subst hSL
  obtain ⟨-, hcol⟩ := retained_landau_wide_domain_conditions _ hWide
  have hcollar : SupportCollar S (S.ef ⁻¹' ΩD) := fun x y hy hxy ↦ hcol y hy _ hxy
  have hc' : c ∈ retainedLayerBonds S (S.ef '' (S.ef ⁻¹' ΩD)) := (retainedLayerBonds_image_preimage S ΩD).ge hc
  have hdrow := (hRows S rfl hRM U₀ α hα hαε hU₀ c fun μ ν x hμν hx ↦ by
    have hin : ∀ {y}, y ∈ (S.ef ⁻¹' S.Ω (c.scale - 1)) ∩ Xc S c.scale (initialFine S c) c.val.2.2 → y ∈ S.ef ⁻¹' ΩD ∩ S.ef ⁻¹' S.Ω (c.scale - 1) := fun hy ↦
      ⟨support_row_inside S hcollar hRM c hc' hy.2, hy.1⟩
    exact hP _ ((Nat.sub_le _ _).trans c.property.1) μ ν x hμν ⟨hin hx.1, hin hx.2.1, hin hx.2.2.1, hin hx.2.2.2⟩).2
  have hac : (c.ac : ℂ) ≠ 0 := by exact_mod_cast c.ac_pos.ne'
  have hXd : HasFDerivAt (fun A ↦ relativeAverage S U₀ A c) ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S ↦ Mat) c).comp
      (Qseq S (fun _ ↦ True) logM U₀).toContinuousLinearMap) 0 := by
    have h1 : (fun A ↦ relativeAverage S U₀ A c) = fun A ↦ (c.ac : ℂ)⁻¹ • PairConcrete.remMap S (fun _ ↦ True) logM U₀ c A := by
      funext A
      rw [← scaledRelativeAverage_eq_remMap, smul_smul, inv_mul_cancel₀ hac, one_smul]
    rw [h1]
    refine (hdrow.const_smul (c.ac : ℂ)⁻¹).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun A ↦ ?_
    change (c.ac : ℂ)⁻¹ • RemainderLink.Lseq S (fun _ ↦ True) logM U₀ c A = _
    rw [RemainderLink.Lseq_apply, smul_smul, inv_mul_cancel₀ hac, one_smul]
    rfl
  have han := hφ.analyticOnNhd 0 (zero_mem_rowPolydiscC (G := G) (ι := LBond S) hr.le)
  have hφ0 : φ 0 = 0 := hφ.map_zero hr.le
  have hd : HasDerivAt (fun t : ℝ ↦ relativeAverage S U₀ (φ (t • b)) c) (Qseq S (fun _ ↦ True) logM U₀ (fderiv ℂ φ 0 b) c) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • b) b 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const b
    have h2 := han.differentiableAt.hasFDerivAt.restrictScalars ℝ
    have h3 : HasDerivAt (fun t : ℝ ↦ φ (t • b)) (fderiv ℂ φ 0 b) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := φ) (l' := (fderiv ℂ φ 0).restrictScalars ℝ) (f := fun t : ℝ ↦ t • b) (0 : ℝ) (by rw [zero_smul]; exact h2) h1
    exact HasFDerivAt.comp_hasDerivAt (l := fun A ↦ relativeAverage S U₀ A c) (f := fun t : ℝ ↦ φ (t • b)) (0 : ℝ)
      (by rw [zero_smul, hφ0]; exact hXd.restrictScalars ℝ) h3
  obtain ⟨D, hD, hDs⟩ := exists_hasDerivAt_constraintField_near_one S hmT h0 hε hV hV₁ hV₂ b
  have hline : Tendsto (fun t : ℝ ↦ t • b) (𝓝 0) (𝓝 0) := by
    have : Continuous fun t : ℝ ↦ t • b := by fun_prop
    simpa using this.tendsto 0
  have hcongr : (fun t : ℝ ↦ constraintField S .mean (retainedBackgroundMovedData V₀ (t • b)) V₀ c) =ᶠ[𝓝 0] fun t : ℝ ↦ relativeAverage S U₀ (φ (t • b)) c := by
    filter_upwards [eventually_principalConstraintField_eq S hmT h0 hε hV₁ hV₂ b, hline.eventually (eventually_mem_rowPolydisc (G := G) (ι := LBond S) hr)] with t h1 h2
    have h3 := congrFun (hφ.real _ (h2 fun c ↦ G.smul_mem_lie (hb c) t)).constraint_eq ⟨c, hc⟩
    exact h1.symm.trans h3.symm
  rw [(hd.congr_of_eventuallyEq hcongr).unique hD]
  exact hDs

end CoreLean.RetainedVariational
