module

public import CoreLean.NearDerivIIIOrbit
public import CoreLean.WilsonLoop.Core.BackgroundField
public import CoreLean.WilsonLoop.Core.ConstraintFieldPair
public import CoreLean.WilsonLoop.Core.CriticalFieldChart
public import CoreLean.WilsonLoop.Core.ExpansionFamilyLocality
public import CoreLean.WilsonLoop.Core.GaugeFieldCones
public import CoreLean.WilsonLoop.Core.MinimiserDerivativeCentre
public import CoreLean.WilsonLoop.Core.MoveCharts
public import CoreLean.WilsonLoop.Core.MoveFieldBounds
public import CoreLean.WilsonLoop.Core.MoveOperators
public import CoreLean.WilsonLoop.Core.SupportMovedMinimiser

/-!
# The derivative of a minimiser on the polydisc of the rows

Let `c(B) = (e^{ia₀φ(B)}U)^w` be the minimiser for the data `e^{iB}V₀`, with the background field
`φ` of a base `(V₀, U)`.  At each complex row `B` of a small polydisc its derivative in a real
direction is `ia₀(H₁𝔡 - D_cκ)c` on the bonds of the Dirichlet domain, with the lift `H₁` of the
constraint field `𝔡` of the data (Core, `lem:complex-minimisers`).

At a real row the configuration `c(B)` is itself a critical field with small bounds, so it is the
centre of a second background field, and the formula is that of a centre.  Both sides are
holomorphic in `B`, so the formula holds at the complex rows.

## Main definitions

* `CoreLean.RetainedVariational.IsRealRow`: the properties of the minimiser at a real row.

## Main statements

* `CoreLean.RetainedVariational.exists_fderiv_gaugedConfig`: the derivative on the polydisc.

## References

* Core `lem:complex-minimisers`, `lem:continuation-independence`, `thm:background-field`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete WalkLocal
  LatticePaths RetainedSmallField RetainedGauge Filter BlockFormDirichlet
open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The minimiser at a real row `B`** of the base `(V₀, U)` with the background field `φ`: the
configuration `c(B) = (e^{ia₀φ(B)}U)^w` has values in `G`, it is critical on `Ω` for the data
`e^{iB}V₀`, which are regular, and the minimisers for the data near `e^{iB}V₀` are the gauged moves
of `c(B)` by a second background field. -/
structure IsRealRow (hG : G.LieInput) (Ω : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) (V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)) (ε : ℝ)
    (B : LBond S → Matrix (Fin N) (Fin N) ℂ) : Prop where
  transform_mem : ∀ x, gaugedTransform S U (aC S • φ B) x ∈ G.carrier
  critical : SupportedCriticalField S hG (S.ef ⁻¹' Ω)
    (restrictSupport S (S.ef ⁻¹' Ω) (gaugedConfig S U (aC S • φ B)))
  data_eq : ∀ c ∈ retainedLayerBonds S Ω,
    retainedBackgroundMovedData V₀ B c = layerData S (gaugedConfig S U (aC S • φ B)) c
  regular : RegularDataOn S Ω (retainedBackgroundMovedData V₀ B) ε
  regular_layerData : RegularDataOn S Ω (layerData S (gaugedConfig S U (aC S • φ B))) ε
  centre : ∃ (ρ B₆ : ℝ) (ψ : (LBond S → Matrix (Fin N) (Fin N) ℂ) →
      Form1 N (SequenceAverages.N0 S)), 0 < ρ ∧
    IsLandauFamilyOn S hG Ω (retainedBackgroundMovedData V₀ B) (gaugedConfig S U (aC S • φ B))
      ρ B₆ ψ ∧
    ∀ μ, ∀ x ∈ bondsOf (S.ef ⁻¹' Ω) μ, ∀ δ : LBond S → Matrix (Fin N) (Fin N) ℂ,
      (∀ c, δ c ∈ G.lie) → ∀ᶠ t : ℝ in 𝓝 0,
        (constraintChartMove S U (φ (B + t • δ)) μ x : Matrix (Fin N) (Fin N) ℂ) =
          constraintChartMove S (gaugedConfig S U (aC S • φ B))
            (ψ (WilsonLoop.layerRows (retainedBackgroundMovedData V₀ (B + t • δ))
              (retainedBackgroundMovedData V₀ B))) μ x

/-- **The reality of a gauged move** (Core, `def:gauged-move`, `def:landau-operators`): the form `A` has
values in `𝔤`, the transformation of the gauged move of `U` by `A` has values in `G`, and the lift
at the gauged move maps data with values in `𝔤` to forms with values in `𝔤`. -/
structure IsRealMove (hG : G.LieInput) (Ω : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) : Prop where
  form_mem : ∀ μ x, A μ x ∈ G.lie
  transform_mem : ∀ x, gaugedTransform S U (aC S • A) x ∈ G.carrier
  lift_mem : ∀ d : LBond S → Matrix (Fin N) (Fin N) ℂ, (∀ c ∈ retainedLayerBonds S Ω, d c ∈ G.lie) →
    ∀ μ x, gaugedLift hG Ω U (aC S • A) d μ x ∈ G.lie

/-- A gauged move of a field which is `1` off the bonds of a set `Z` is `1` off these bonds, if the
move is supported on a part of `Z` and `Z` contains the neighbours of `Ω₁`. -/
theorem retainedBaseGaugeExtension_gaugedConfig {hG : G.LieInput} {Ω : Set (Tor (ellT S.L S.mT))}
    {Z : Set (Site (SequenceAverages.N0 S))} (hΩ : S.Ω 1 ⊆ Ω) (hΩZ : S.ef ⁻¹' Ω ⊆ Z)
    (hnear : ∀ μ x, S.ef x ∈ S.Ω 1 → x + unit _ μ ∈ Z ∧ x - unit _ μ ∈ Z)
    {U : Config N (SequenceAverages.N0 S)}
    (hU : retainedBaseGaugeExtension (S := S) Z U = U) {A : Form1 N (SequenceAverages.N0 S)}
    (hA : piF1 hG (S.ef ⁻¹' Ω) A = A) :
    retainedBaseGaugeExtension (S := S) Z (gaugedConfig S U (aC S • A)) =
      gaugedConfig S U (aC S • A) := by
  funext μ x
  by_cases hx : x ∈ Z ∧ x + unit _ μ ∈ Z
  · simp only [retainedBaseGaugeExtension, ite_eq_left hx]
  have hx₁ : S.ef x ∉ S.Ω 1 := fun h ↦ hx ⟨hΩZ (hΩ h), (hnear μ x h).1⟩
  have hx₂ : S.ef (x + unit _ μ) ∉ S.Ω 1 := fun h ↦ hx ⟨by
    have h₁ := (hnear μ _ h).2
    rwa [add_sub_cancel_right] at h₁, hΩZ (hΩ h)⟩
  have hw {y : Site (SequenceAverages.N0 S)} (hy : S.ef y ∉ S.Ω 1) :
      gaugedTransform S U (aC S • A) y = 1 :=
    admissibleTransformationWith_eq_one_of_not_mem S .mean _ U _ hy
  have hA₀ : A μ x = 0 := eq_zero_of_piF1_eq_of_not_bondOf hA fun h ↦ hx ⟨hΩZ h.1, hΩZ h.2⟩
  have hU₁ : U μ x = 1 := by
    rw [← hU]
    simp only [retainedBaseGaugeExtension, ite_eq_right hx]
  have h₁ : AverageHolo.moveC U (aC S • A) μ x = 1 := by
    simp only [AverageHolo.moveC, Pi.smul_apply, hA₀, smul_zero, expU_zero, one_mul, hU₁]
  simp only [retainedBaseGaugeExtension, ite_eq_right hx, gaugedConfig, Config.gauge, hw hx₁,
    hw hx₂, h₁, inv_one, mul_one]

/-- **The derivative of a minimiser on the polydisc of the rows** (Core, `lem:complex-minimisers`).
The block size `L^{m₁}` and the range `R₁` can be chosen with `m₁ ≥ m_min`. -/
theorem exists_fderiv_gaugedConfig [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) (hodd : Odd L) (mMin : ℕ) :
    ∃ (m₁ R₁ : ℕ) (ϑ ϱ C : ℝ), mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 0 < ϑ ∧ 0 < C ∧
      ∀ S : SeqDom, S.L = L → S.mM = m₁ → R₁ ≤ S.R → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      2 ≤ S.mT → 16 ≤ ellT S.L S.mT → 10 * S.L ^ m₁ < S.L ^ S.mT →
      ∀ (Ω : Set (Tor (ellT S.L S.mT))) (Z : Set (Site (SequenceAverages.N0 S))),
      S.IsWide Ω → SupportCollar S (S.ef ⁻¹' Ω) →
      (∃ C : Set (Tor (ellT S.L S.mT)), C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧
        Ω = ⋃ x ∈ C, cell (sM S 0) x) →
      S.ef ⁻¹' Ω ⊆ Z → RetainedBaseNeighbourhood S m₁ R₁ Ω Z →
      ∀ (U : Config N (SequenceAverages.N0 S)) (V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      LatticeKappa.IsGField G U → retainedBaseGaugeExtension (S := S) Z U = U →
      RetainedBaseFieldBounds (S := S) hG Z U ϑ → (∀ c, V₀ c ∈ G.carrier) →
      RegularDataOn S Ω V₀ ϑ →
      ∀ (φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S))
        (r r' B₆ : ℝ), 0 ≤ r' → r' ≤ r → r' ≤ ϑ → 0 ≤ B₆ → B₆ * r' ≤ ϑ →
      IsLandauFamilyOn S hG Ω V₀ U r B₆ φ → (∀ B, piF1 hG (S.ef ⁻¹' Ω) (φ B) = φ B) →
      (∀ B ∈ rowPolydisc G (LBond S) r', IsRealRow hG Ω U V₀ φ ϑ B) →
      ∀ B ∈ rowPolydiscC G (LBond S) r',
        IsContinuedAt hG Ω U V₀ (fun B ↦ aC S • φ B) B ∧ HasMoveCharts G S U (φ B) C ∧
        HasMoveOperators hG Ω U (φ B) ∧
        (B ∈ rowPolydisc G (LBond S) r' → IsRealMove hG Ω U (φ B)) ∧
        ∀ δ : LBond S → Matrix (Fin N) (Fin N) ℂ, (∀ c, δ c ∈ G.lie) →
        ∀ μ, ∀ x ∈ bondsOf (S.ef ⁻¹' Ω) μ,
          fderiv ℂ (fun B ↦ (gaugedConfig S U (aC S • φ B) μ x : Matrix (Fin N) (Fin N) ℂ)) B δ =
            (Complex.I * aC S) • (gaugedLift hG Ω U (aC S • φ B) (dataDeriv V₀ δ B) μ x -
              D0 (aC S) (gaugedConfig S U (aC S • φ B))
                (gaugedKappa hG Ω U (aC S • φ B) (dataDeriv V₀ δ B)) μ x) *
              (gaugedConfig S U (aC S • φ B) μ x : Matrix (Fin N) (Fin N) ℂ) := by
  have hcx : G.carrier ≤ G.complexified := G.carrier_le_complexified
  have hGc : IsClosed G.mats := G.isClosed_mats
  obtain ⟨R₀, hR₀⟩ : ∃ R : SeqDom, R.L = L := ⟨SeqDom.torus L hodd hL, rfl⟩
  have hh : 1 ≤ hS R₀ := by have := L_eq R₀; omega
  obtain ⟨mO, RO, ϑO, ϱO, hϑO, hO⟩ := exists_hasMoveOperators hG hL hodd
  obtain ⟨m₁, R₁, a, ε₀, rb, B₆b, a₅, ϱb, hm₁, hm₂, hR₁, ha, hε₀, hrb, -, ha₅, hbg⟩ :=
    exists_backgroundField_at_criticalField hG ⟨R₀, hR₀⟩ (max mMin mO)
  obtain ⟨ρC, C, hρC, hC, hcharts⟩ := exists_hasMoveCharts G (hS R₀) hh
  obtain ⟨cY, hcY, hcones⟩ := exists_chartBoth_goodBoth G hG hGc (hS R₀) hh
  obtain ⟨cQ, hcQ, hQ⟩ := exists_hasFDerivAt_relativeAverage G hG hGc (hS R₀) hh
  obtain ⟨εp, rp, hεp, hrp, hpair⟩ := exists_analyticAt_constraintField_pair G hL
  have hN : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  -- the constant of the moved fields
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (L : ℝ) ^ 2 * ((L : ℝ) ^ 3 * (11 + 2560 * N)) := ⟨_, rfl⟩
  have hκ₁ : (L : ℝ) ^ 3 * (11 + 2560 * N) ≤ κ := by
    rw [hκ]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hL₁)
  have hκ₂ : (L : ℝ) ^ 2 ≤ κ := by
    rw [hκ]
    refine le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hL₁) ?_)
    have : (0 : ℝ) ≤ 2560 * N := by positivity
    linarith only [this]
  have hκ₀ : 0 < κ := (by positivity : (0 : ℝ) < (L : ℝ) ^ 2).trans_le hκ₂
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = min a (min ρC (min cY cQ)) := ⟨_, rfl⟩
  have hq₀ : 0 < q := by rw [hq]; positivity
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min (q / κ) (min (1 / (512 * Real.sqrt N)) (min ϑO
    (min ε₀ (min εp (min rp ρC))))) := ⟨_, rfl⟩
  have hϑ₀ : 0 < ϑ := by rw [hϑ]; positivity
  have hϑq : κ * ϑ ≤ q := (le_div_iff₀' hκ₀).1 (hϑ ▸ min_le_left _ _)
  have hϑ' : ϑ ≤ min (1 / (512 * Real.sqrt N)) (min ϑO (min ε₀ (min εp (min rp ρC)))) :=
    hϑ ▸ min_le_right _ _
  simp only [le_min_iff] at hϑ'
  obtain ⟨hϑN, hϑO', hϑε, hϑp, hϑr, hϑC⟩ := hϑ'
  have hqa : q ≤ a := hq ▸ min_le_left _ _
  have hqC : q ≤ ρC := hq ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hqY : q ≤ cY := hq ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hqQ : q ≤ cQ := hq ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨m₁, max R₁ RO, ϑ, max ϱO ϱb, C, (le_max_left _ _).trans hm₁, hm₂, hϑ₀, hC, ?_⟩
  intro S hSL hmM hR hϱ hmT h16 h10 Ω Z hW hcollar hcell hΩZ hZ U V₀ hU hUe hUb hV₀ hVreg φ r r' B₆
    hr' hrr' hr'ϑ hB₆ hB₆r hφ hφpi hreal
  subst hSL
  have hSh : hS S = hS R₀ := by have h₁ := L_eq S; have h₂ := L_eq R₀; omega
  have hLpos : 0 < S.L := S.Lpos
  have hRM : 2 * S.L ≤ S.R * S.L ^ S.mM :=
    ((Nat.mul_le_mul_right S.L (by decide : 2 ≤ 21)).trans
      ((hR₁.trans (le_max_left _ _)).trans hR)).trans (Nat.le_mul_of_pos_right _ (pow_pos hLpos _))
  have hRM' : S.L ≤ S.R * S.L ^ S.mM := (Nat.le_mul_of_pos_left _ (by decide)).trans hRM
  have hsize := level_size_all S hmT
  have hsize' (j : ℕ) (_ : j < S.k) : 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k j := by
    have := hsize j; omega
  have hZb : RetainedBaseNeighbourhood S m₁ R₁ Ω Z := hZ.mono le_rfl (le_max_left _ _)
  have hZO : RetainedBaseNeighbourhood S mO RO Ω Z :=
    hZ.mono ((le_max_right _ _).trans hm₁) (le_max_right _ _)
  have hpow : 10 * S.L ^ mO < S.L ^ S.mT := (Nat.mul_le_mul_left 10
    (Nat.pow_le_pow_right hLpos ((le_max_right _ _).trans hm₁))).trans_lt h10
  have hΩ₁ : S.Ω 1 ⊆ Ω := by
    intro y hy
    rcases hW with h | h
    · rw [h]; exact Set.mem_univ _
    · exact h y ⟨y, hy, by
        rw [dist_self]; exact mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos _).le⟩
  have hp (ν : Fin 4) (y : Site (SequenceAverages.N0 S)) : Blocks.dinf (y + unit _ ν) y ≤ 1 :=
    CoreLean.dinf_add_unit y ν
  have hnear (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : S.ef x ∈ S.Ω 1) :
      x + unit _ μ ∈ Z ∧ x - unit _ μ ∈ Z := by
    have h := retained_base_near_sites_two Ω Z hZb x (SFBounds.mem_nearD_of_mem (hΩ₁ hx))
    refine ⟨h _ ((hp μ x).trans (by decide)), h _ ?_⟩
    have h₁ := hp μ (x - unit _ μ)
    rw [sub_add_cancel, Blocks.dinf_comm] at h₁
    exact h₁.trans (by decide)
  -- the charts of a small form at a field with the bounds
  have hblock {F : Config N (SequenceAverages.N0 S)} {α : ℝ} (hα : 0 ≤ α)
      (hF : RetainedBaseFieldBounds (S := S) hG Z F α) (p : BPt S) (hp : 1 ≤ p.val.1) :
      DeterminingBlockPlaquetteChart S p F α :=
    determiningBlockPlaquetteChart_of_baseFieldBounds hcollar hRM hΩZ hα hF hp
  -- the norm of the field on the polydisc
  have hφn {B : LBond S → Mat} (hB : B ∈ rowPolydiscC G (LBond S) r') :
      backgroundFieldNorm U (φ B) ≤ ϑ :=
    ((hφ.complex B ⟨hB.1, hB.2.trans hrr'⟩).backgroundFieldNorm_le.trans
      (mul_le_mul_of_nonneg_left hB.2 hB₆)).trans hB₆r
  have hφl (B : LBond S → Mat) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      φ B μ x ∈ G.lieC := by
    rw [← hφpi B]; exact QLieC.piF1_mem hG _ _ μ x
  have hLϑ : (S.L : ℝ) ^ 2 * ϑ ≤ q := (mul_le_mul_of_nonneg_right hκ₂ hϑ₀.le).trans hϑq
  have hmc {B : LBond S → Mat} (hB : B ∈ rowPolydiscC G (LBond S) r') :
      HasMoveCharts G S U (φ B) C :=
    hcharts S hSh U ϑ hϑ₀.le (hLϑ.trans hqC) hU (hblock hϑ₀.le hUb) (φ B) fun μ x ↦
      ((mul_norm_le_backgroundFieldNorm le_rfl μ).trans (hφn hB)).trans hϑC
  have hmo {B : LBond S → Mat} (hB : B ∈ rowPolydiscC G (LBond S) r') :
      HasMoveOperators hG Ω U (φ B) :=
    hO S rfl (((le_max_right _ _).trans hm₁).trans hmM.ge) hpow ((le_max_left _ _).trans hϱ) hRM' Ω
      hW hcell Z hZO U hU hUe
      (retainedBaseFieldBounds_mono hUb hϑO') (φ B) (hφl B) (hφpi B) ((hφn hB).trans hϑO')
  have hct {B : LBond S → Mat} (hB : B ∈ rowPolydiscC G (LBond S) r') :
      IsContinuedAt hG Ω U V₀ (fun B ↦ aC S • φ B) B := {
    analyticAt := (hφ.analyticOnNhd B ⟨hB.1, hB.2.trans hrr'⟩).fun_const_smul
    chart := (hmc hB).chart
    chart_move := (hmc hB).chart_move
    lift := (hmo hB).lift
    data := (hpair S rfl hRM Ω hW V₀ ϑ hϑ₀.le hϑp hVreg hV₀ B
      ((hB.2.trans hr'ϑ).trans hϑr)).1 }
  -- a real row: the minimiser is the centre of a second background field
  suffices key : ∀ B ∈ rowPolydisc G (LBond S) r', IsRealMove hG Ω U (φ B) ∧
      ∀ δ : LBond S → Mat, (∀ c, δ c ∈ G.lie) → ∀ μ, ∀ x ∈ bondsOf (S.ef ⁻¹' Ω) μ,
        fderiv ℂ (fun B ↦ (gaugedConfig S U (aC S • φ B) μ x : Mat)) B δ =
          (Complex.I * aC S) • (gaugedLift hG Ω U (aC S • φ B) (dataDeriv V₀ δ B) μ x -
            D0 (aC S) (gaugedConfig S U (aC S • φ B))
              (gaugedKappa hG Ω U (aC S • φ B) (dataDeriv V₀ δ B)) μ x) *
            (gaugedConfig S U (aC S • φ B) μ x : Mat) by
    intro B hB
    exact ⟨hct hB, hmc hB, hmo hB, fun hBr ↦ (key B hBr).1, fun δ hδ μ x hx ↦
      fderiv_gaugedConfig_eq_of_real hsize' (fun B ↦ truncD_smul_of_piF1_eq hG (aC S) (hφpi B))
        (fun B hB ↦ hct hB) (fun B hB ↦ (key B hB).2 δ hδ μ x hx) hB⟩
  intro B hB
  have hBc : B ∈ rowPolydiscC G (LBond S) r' := ⟨fun c ↦ G.lie_subset_lieC (hB.1 c), hB.2⟩
  have hrow := hreal B hB
  have hlie : ∀ μ x, φ B μ x ∈ G.lie := (hφ.real B ⟨hB.1, hB.2.trans hrr'⟩).mem_lie
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (S.L : ℝ) ^ 3 * (ϑ + (10 + 2560 * N) * ϑ) := ⟨_, rfl⟩
  have hα₀ : 0 ≤ α := by rw [hα]; positivity
  have hακ : α ≤ q := by
    refine le_trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right hκ₁ hϑ₀.le)) hϑq
    rw [hα]; ring
  have hLα : (S.L : ℝ) ^ 2 * α ≤ q := by
    refine le_of_eq_of_le ?_ hϑq
    rw [hα, hκ]; ring
  have hVG : LatticeKappa.IsGField G (AverageHolo.moveC U (aC S • φ B)) := fun μ x ↦ by
    have h₁ : (aC S • φ B) μ x ∈ G.lie := G.smul_mem_lie (hlie μ x) (SequenceAverages.a0 S)
    exact G.carrier.mul_mem (RelativeAverage.exp_mem_of_lie G h₁) (hU μ x)
  have hcG : LatticeKappa.IsGField G (gaugedConfig S U (aC S • φ B)) := fun μ x ↦
    G.carrier.mul_mem (G.carrier.mul_mem (hrow.transform_mem x) (hVG μ x))
      (G.carrier.inv_mem (hrow.transform_mem _))
  have hVb : RetainedBaseFieldBounds (S := S) hG Z (AverageHolo.moveC U (aC S • φ B)) α := by
    rw [hα]
    exact retainedBaseFieldBounds_moveC hG hcx hRM' (by omega) hU hϑ₀.le hϑN hϑ₀.le hϑN hUb hlie
      (hφn hBc)
  have hcb : RetainedBaseFieldBounds (S := S) hG Z (gaugedConfig S U (aC S • φ B)) α := by
    rw [hα]
    exact retainedBaseFieldBounds_constraintChartMove hG hcx hRM' (by omega) hU hϑ₀.le hϑN hϑ₀.le hϑN
      hUb hlie (hφn hBc) hrow.transform_mem
  have hcone := hcones S hSh hmT (S.ef ⁻¹' Ω) hcollar hRM (AverageHolo.moveC U (aC S • φ B)) hVG α
    hα₀ (hLα.trans hqY) (fun i μ ν x _ hx ↦ by
      rcases Nat.lt_or_ge S.k i with hi | hi
      · have h₁ : x ∈ S.toDomSeq.Ω i := S.mem_toDomSeq_Ω.2 hx.1.1
        rw [S.toDomSeq.Ω_empty hi] at h₁
        exact absurd h₁ (Set.notMem_empty x)
      · exact hs_plaq_sub_one_le_of_baseFieldBounds hΩZ hVb hi hx)
    (gaugedTransform S U (aC S • φ B)) hrow.transform_mem
  have hwc : ∀ x, gaugedTransform S U (aC S • φ B) x ∈ G.complexified := (hmc hBc).mem (hφl B)
  have hcov : LiftCovHyp hG (AverageHolo.moveC U (aC S • φ B)) (gaugedTransform S U (aC S • φ B)) Ω :=
    LiftCovHyp.of_charts hG Ω hsize hwc (fun x ↦ G.complexified.inv_mem (hwc x)) hcone.1 hcone.2
  have hchart₁ := (hcharts S hSh (gaugedConfig S U (aC S • φ B)) α hα₀ (hLα.trans hqC) hcG
    (hblock hα₀ hcb) 0 (fun μ x ↦ by
      rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]; exact hρC.le)).chart
  rw [smul_zero, RelativeAverage.moveC_zero] at hchart₁
  have hVd : ∀ c, retainedBackgroundMovedData V₀ B c ∈ G.carrier :=
    retainedBackgroundMovedData_mem_carrier hV₀ hB.1
  have hcU : retainedBaseGaugeExtension (S := S) Z (gaugedConfig S U (aC S • φ B)) =
      gaugedConfig S U (aC S • φ B) :=
    retainedBaseGaugeExtension_gaugedConfig hΩ₁ hΩZ hnear hUe (hφpi B)
  obtain ⟨φ₁, hφ₁⟩ := hbg S rfl hmM ((le_max_left _ _).trans hR) ((le_max_right _ _).trans hϱ) h16 h10
    Ω Z hW hcollar hcell hΩZ hZb (gaugedConfig S U (aC S • φ B)) (retainedBackgroundMovedData V₀ B) ϑ
    hϑ₀.le hϑε hcG hcU (retainedBaseFieldBounds_mono hcb (hακ.trans hqa)) hVd hrow.regular
    hrow.data_eq hrow.regular_layerData hrow.critical
  have hcf : DifferentiableAt ℂ (fun B' : LBond S → Mat ↦
      constraintField S .mean (retainedBackgroundMovedData (retainedBackgroundMovedData V₀ B) B')
        (retainedBackgroundMovedData V₀ B)) 0 := by
    have h₁ := (hpair S rfl hRM Ω hW (retainedBackgroundMovedData V₀ B) ϑ hϑ₀.le hϑp hrow.regular hVd
      0 (by rw [norm_zero]; exact hrp.le)).1.differentiableAt
    have h₂ : DifferentiableAt ℂ (fun B' : LBond S → Mat ↦ (B', (0 : LBond S → Mat))) 0 :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    have h₃ := DifferentiableAt.comp (0 : LBond S → Mat)
      (f := fun B' : LBond S → Mat ↦ (B', (0 : LBond S → Mat)))
      (g := fun q : (LBond S → Mat) × (LBond S → Mat) ↦ constraintField S .mean
        (retainedBackgroundMovedData (retainedBackgroundMovedData V₀ B) q.1)
        (retainedBackgroundMovedData (retainedBackgroundMovedData V₀ B) q.2)) h₁ h₂
    have h₀ : retainedBackgroundMovedData (retainedBackgroundMovedData V₀ B) 0 =
        retainedBackgroundMovedData V₀ B := by
      funext c
      simp only [retainedBackgroundMovedData, Pi.zero_apply, smul_zero, expU_zero, one_mul]
    simpa only [Function.comp_def, h₀] using h₃
  obtain ⟨ρ, B₆', ψ, hρ, hψ, heq⟩ := hrow.centre
  refine ⟨⟨hlie, hrow.transform_mem, fun d hd μ x ↦ ?_⟩, fun δ hδ μ x hx ↦ ?_⟩
  · rw [← dirichletH1_gaugedConfig_eq (X := aC S • φ B) hcov hcone.1 (hmo hBc).pairData
      hφ₁.continuationPairData hW (hmM ▸ hm₂) hRM d]
    exact hφ₁.dirichletH1_mem_lie hd μ x
  exact fderiv_gaugedConfig_of_centre (hG := hG) (Ω := Ω) (U := U) (V₀ := V₀) (φ := φ) (B := B)
    (δ := δ) (hct hBc) hcov hcone.1 (hmo hBc).pairData (hmM ▸ hm₂) hchart₁ (hmc hBc).near
    (fun x X ↦ ((hmc hBc).norm_Ad_le x X).1) (φ₁ := φ₁) (ψ₁ := ψ) hφ₁ hrb ha₅ hcollar hRM hρ hψ
    (hQ S hSh hRM (S.ef ⁻¹' Ω) Z hcollar hΩZ (gaugedConfig S U (aC S • φ B)) hcG α hα₀
      (hLα.trans hqQ) hcb) hsize' hcf hV₀ hB.1 hδ μ x (heq μ x hx δ hδ)

end CoreLean.RetainedVariational
