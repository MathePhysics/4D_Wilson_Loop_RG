module

public import CoreLean.GridDG28
public import CoreLean.LAStepGridRep
public import CoreLean.CubeFixedChart
public import CoreLean.LP5i
public import CoreLean.WilsonLoop.Core.CubeSystemSeqDom
public import CoreLean.WilsonLoop.Core.RetainedDerivedCharts

@[expose] public section

/-!
# The derived configurations do not depend on the chart and on the sequence of domains

The derived configuration `U_{m,Z}(𝐔; U)` of `def:derived-minimiser` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) is the configuration of a
chart of `lem:support-moved-minimiser`, picked by choice (`RetainedSmallField.derivedMinimiser`).

## Main statements

* `RetainedSmallField.exists_supportChart_moved_eq`: two charts at one pair have the same configuration on the bonds of the support, in the range
  `RetainedUnit.GridCond` of the constants; the configurations are the minimal ones in the axial gauge at the real functions `B`, and holomorphic in `B`.
* `RetainedSmallField.exists_hasDerivedChart_of_hypotheses`: the hypotheses of the definition give a chart.
* `WilsonLoop.DomainSeq.exists_derivedMinimiser_eq`: the derived configurations of two sequences of domains of the same scales and the same block size agree
  on the bonds of the unions of cubes.
* `WilsonLoop.DomainSeq.exists_derivedBounds_of`: the condition (iv) of `def:pair-space` (`RetainedSmallField.DerivedBounds`) for two sequences of
  domains of the same scales and the same block size: that for one gives that for the other.

## References

* Core `def:derived-minimiser`, `lem:support-moved-minimiser`, `def:pair-space`(iv).
-/

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete RetainedVariational RetainedGauge MultiscaleAverages
  Logarithm BlockFormDirichlet BlockPaths WalkLocal RetainedAxialRepresentative GridMaps

variable {N : ℕ} [NeZero N]

/-- **Two charts at one pair have the same configuration on the bonds of the support** (Core, `def:derived-minimiser`), in the range of the constants of the
grid maps: the moved data are regular (`retained_background_moved_supported_regular`), so that they have an orbit of minimal configurations
(`DerivedConstants.Good`), and `same_base_moved` applies. -/
theorem exists_supportChart_moved_eq (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C r : ℝ, 0 < c ∧ 0 < C ∧ 0 < r ∧ ∀ (Q : SeqDom), hS Q = h → ∀ (P : DerivedConstants hG Q.L), P.Good → RetainedUnit.GridCond c C r P →
      ∀ (hm : P.m₁ ≤ Q.mM) (Y : Set (Tor (ellT Q.L Q.mT))), Q.L * P.R₂ * Q.L ^ P.m₁ ≤ Q.L ^ Q.mM → 27 ≤ Q.R → 10 * Q.L ^ Q.mM < Q.L ^ Q.mT →
        RetainedSupportWideCollar Q P.m₁ P.R₂ Y →
      ∀ (U V : SupportedConfig (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
          (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) N)
        (d d₂ : SupportChart hG Q P hm Y U V), (∀ b, supportDeviation hG Q P hm Y U V b ∈ G.lieC) →
        restrictSupport (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
            (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) (d.moved (supportDeviation hG Q P hm Y U V)) =
          restrictSupport (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
            (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) (d₂.moved (supportDeviation hG Q P hm Y U V)) := by
  obtain ⟨cax, hcax, hAx⟩ := retained_support_axial_good G hG hGc h hh
  obtain ⟨rMD, CMD, hrMD, hCMD, hMD⟩ := retained_background_moved_supported_regular G hGc (2 * h + 1)
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨cax, CMD, rMD, hcax, by linarith only [hCMD], hrMD, ?_⟩
  intro Q hQ P hP hcond hm Y hMesh h27 hTor hWide U V d d₂ hBl
  have hR₂5 : 5 ≤ P.R₂ := by have := hP.2.2.1; omega
  obtain ⟨hcol, hRM, hRT, hTorA, hWideA⟩ := reblock_facts Q hm hMesh h27 hTor hWide hR₂5
  set T := retainedBaseReblock Q P.m₁ hm (retained_base_cells hm) with hT
  have hTL : T.L = 2 * h + 1 := by rw [← hQ]; exact SequenceAverages.L_eq Q
  have hTh : hS T = h := hQ
  have hB₃0 : 0 ≤ P.B₃ := zero_le_one.trans hP.2.2.2.2.2.1
  have hε := d.nonneg
  have hCd := P.one_le_C_d
  have hCd0 : 0 ≤ P.C_d := zero_le_one.trans hCd
  have hCMD0 : 0 ≤ CMD := by linarith only [hCMD]
  have hCdε : d.ε₁ ≤ P.C_d * d.ε₁ := le_mul_of_one_le_left hε hCd
  -- the range of `ε₁`
  have hle : P.C_d' * (CMD * (P.C_d * d.ε₁)) ≤ CMD * P.C_d * P.aV1' := by
    calc P.C_d' * (CMD * (P.C_d * d.ε₁)) = CMD * P.C_d * (P.C_d' * d.ε₁) := by ring
      _ ≤ CMD * P.C_d * P.aV1' := mul_le_mul_of_nonneg_left d.admissible (mul_nonneg hCMD0 hCd0)
  have hCa : CMD * (P.C_d * d.ε₁) ≤ min P.aV1 rMD := le_of_mul_le_mul_left (hle.trans hcond.1) P.C_d'_pos
  have hCMDa : CMD * (P.C_d * d.ε₁) ≤ P.aV1 := hCa.trans (min_le_left _ _)
  have hεr : P.C_d * d.ε₁ ≤ rMD :=
    (le_mul_of_one_le_left (mul_nonneg hCd0 hε) (by linarith only [hCMD])).trans (hCa.trans (min_le_right _ _))
  have hcs : ((T.L : ℕ) : ℝ) ^ 2 * (P.B₃ * (CMD * (P.C_d * d.ε₁))) ≤ cax := by
    refine le_of_mul_le_mul_left ?_ P.C_d'_pos
    calc P.C_d' * ((Q.L : ℝ) ^ 2 * (P.B₃ * (CMD * (P.C_d * d.ε₁)))) = (Q.L : ℝ) ^ 2 * (P.B₃ * (P.C_d' * (CMD * (P.C_d * d.ε₁)))) := by ring
      _ ≤ (Q.L : ℝ) ^ 2 * (P.B₃ * (CMD * P.C_d * P.aV1')) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hB₃0) (sq_nonneg _)
      _ ≤ cax * P.C_d' := hcond.2
      _ = P.C_d' * cax := mul_comm _ _
  have hdataC : SupportedRegularData T (SeqDom.ef T ⁻¹' Y) (supportData hG Q P hm Y U) (P.C_d * d.ε₁) :=
    fun j μ ν x hp hc ↦ (d.data j μ ν x hp hc).trans hCdε
  refine same_base_moved hGc d d₂ hcol hRM hComplex (cax := cax) (fun X α hα hαc hX ↦ (hAx T hTh hRM _ hcol X α hα hαc hX).1)
    (r := min (P.C_d * d.ε₁) (P.C_d * d₂.ε₁)) (lt_min ((norm_nonneg _).trans_lt d.small) ((norm_nonneg _).trans_lt d₂.small)) (min_le_left _ _)
    (min_le_right _ _) (fun B hB hBr ↦ ?_) _ (lt_min d.small d₂.small) hBl
  obtain ⟨hmv, hreg⟩ := hMD T hTL hRM Y hWideA _ (P.C_d * d.ε₁) (mul_nonneg hCd0 hε) hεr hdataC d.data_mem B (hB.le.trans (min_le_left _ _)) hBr
  have h0 : 0 ≤ CMD * (P.C_d * d.ε₁) := mul_nonneg hCMD0 (mul_nonneg hCd0 hε)
  exact ⟨P.B₃ * (CMD * (P.C_d * d.ε₁)), mul_nonneg hB₃0 h0, hcs, hP.2.2.2.2.2.2 T rfl rfl hRT hTorA Y hWide _ _ h0 hCMDa hmv hreg⟩

/-- **The derived configuration is defined if the hypotheses of the definition hold** (Core, `def:derived-minimiser`): the hypotheses give a chart of
`lem:support-moved-minimiser`, in the range `RetainedUnit.GridCond c 1 1` of the constants. The data have an orbit of minimal configurations
(`DerivedConstants.Good`), and `supportChart_exists_eps` applies. -/
theorem exists_hasDerivedChart_of_hypotheses (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ (P : DerivedConstants hG S.L), P.Good → RetainedUnit.GridCond c 1 1 P →
      ∀ {mc : ℕ} (hmc : mc ≤ S.mT) (hm : P.m₁ ≤ mc), S.L * P.R₂ * S.L ^ P.m₁ ≤ S.L ^ mc → P.ϱ ≤ ((27 * S.L ^ mc : ℕ) : ℝ) → 10 * S.L ^ mc < S.L ^ S.mT →
      ∀ n (hn : n ≤ S.k) (Z : Set (Tor (ellT S.L S.mT))), RetainedSupportWideCollar (derivedSeq S hG P mc n hn hmc Z) P.m₁ P.R₂ Z →
      ∀ U V : Config N (SequenceAverages.N0 S), DerivedHypotheses S hG P mc n hn hmc hm Z U V → HasDerivedChart S P mc n hn hmc hm Z U V := by
  obtain ⟨c, hc, hex⟩ := supportChart_exists_eps G hG hGc hconn h hh
  refine ⟨c, hc, ?_⟩
  intro S hS' P hP hcond mc hmc hm hMesh hϱ hTor n hn Z hWide U V hyp
  obtain ⟨ε₁, hε, hadm, hmem, hdata, hdef, hsmall⟩ := hyp
  have hR₂5 : 5 ≤ P.R₂ := by have := hP.2.2.1; omega
  obtain ⟨hcol, hRM, hRT, hTorA, -⟩ := reblock_facts (derivedSeq S hG P mc n hn hmc Z) hm hMesh le_rfl hTor hWide hR₂5
  have hB₃0 : 0 ≤ P.B₃ := zero_le_one.trans hP.2.2.2.2.2.1
  have hCd := P.one_le_C_d
  have haV := P.aV1'_pos.le
  have hle : P.aV1' ≤ 1 * P.C_d * P.aV1' := by rw [one_mul]; exact le_mul_of_one_le_left haV hCd
  have hε1 : ε₁ ≤ P.aV1 :=
    le_of_mul_le_mul_left ((hadm.trans hle).trans (hcond.1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) P.C_d'_pos.le))) P.C_d'_pos
  have hcs : (S.L : ℝ) ^ 2 * (P.B₃ * ε₁) ≤ c := by
    refine le_of_mul_le_mul_left ?_ P.C_d'_pos
    calc P.C_d' * ((S.L : ℝ) ^ 2 * (P.B₃ * ε₁)) = (S.L : ℝ) ^ 2 * (P.B₃ * (P.C_d' * ε₁)) := by ring
      _ ≤ (S.L : ℝ) ^ 2 * (P.B₃ * (1 * P.C_d * P.aV1')) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hadm.trans hle) hB₃0) (sq_nonneg _)
      _ ≤ c * P.C_d' := hcond.2
      _ = P.C_d' * c := mul_comm _ _
  have hOrb := hP.2.2.2.2.2.2 (derivedReblock S hG P mc n hn hmc hm Z) rfl rfl hRT hTorA Z hWide _ ε₁ hε hε1 hmem hdata
  obtain ⟨d, -⟩ := hex (derivedSeq S hG P mc n hn hmc Z) hS' P hm Z hMesh le_rfl hϱ hTor hWide hcol hRM _ _ hε hadm hcs hB₃0 hmem hdata hdef hsmall hOrb
  exact ⟨SupportChart.toDerived d⟩

end RetainedSmallField

namespace WilsonLoop

open Lattices SequenceAverages RetainedSmallField RetainedVariational PairConcrete RetainedUnit LatticePaths

variable {N : ℕ} [NeZero N]

namespace DomainSeq

/-- **The derived configurations of two sequences of domains of the same scales agree** on the bonds of the union `Z` of cubes (Core,
`def:derived-minimiser`): the minimal sequence of `Z` does not read the domains, the charts of one are the charts of the other, and two charts at one pair
have the same configuration (`exists_supportChart_moved_eq`); if there is no chart, both are the trivial configuration. -/
theorem exists_derivedMinimiser_eq (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C r : ℝ, 0 < c ∧ 0 < C ∧ 0 < r ∧ ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R'] (D : DomainSeq S e he R)
      (D' : DomainSeq S e he R'), S.L = 2 * h + 1 → ∀ (P : DerivedConstants hG D.toSeqDom.L), P.Good → GridCond c C r P →
      ∀ {mc : ℕ} (hmc : mc ≤ S.mT) (hm : P.m₁ ≤ mc), S.L * P.R₂ * S.L ^ P.m₁ ≤ S.L ^ mc → 10 * S.L ^ mc < S.L ^ S.mT → mc + 1 ≤ e →
      ∀ m (hmk : m ≤ S.k) (Z : Set (Tor (ellT S.L S.mT))), 1 ≤ m → IsCubeUnion D.toSeqDom (gridSide D.toSeqDom (S.L ^ e) (m - 1)) Z →
      ∀ U V : Config N S.size, (∀ b, derivedDeviation D.toSeqDom hG P mc m hmk hmc hm Z
          (restrictSupport (derivedReblock D.toSeqDom hG P mc m hmk hmc hm Z)
            (SeqDom.ef (derivedReblock D.toSeqDom hG P mc m hmk hmc hm Z) ⁻¹' Z) (U.cast D.size_eq_N0))
          (restrictSupport (derivedReblock D.toSeqDom hG P mc m hmk hmc hm Z)
            (SeqDom.ef (derivedReblock D.toSeqDom hG P mc m hmk hmc hm Z) ⁻¹' Z) (V.cast D.size_eq_N0)) b ∈ G.lieC) →
      ∀ μ x, x ∈ SequenceOperators.bondsOf (fineSet D.toSeqDom Z) μ →
        derivedMinimiser D.toSeqDom hG P mc m hmk hmc hm Z (U.cast D.size_eq_N0) (V.cast D.size_eq_N0) μ x =
          derivedMinimiser D'.toSeqDom hG P mc m hmk hmc hm Z (U.cast D'.size_eq_N0) (V.cast D'.size_eq_N0) μ x := by
  classical
  obtain ⟨c, C, r, hc, hC, hr, hmain⟩ := exists_supportChart_moved_eq G hG hGc hconn h hh
  refine ⟨c, C, r, hc, hC, hr, ?_⟩
  intro S e he R R' _ _ D D' hL P hP hcond mc hmc hm hMesh hTor hme m hmk Z hm1 hZ U V hBl μ x hx
  have hmT : mc + m ≤ S.mT + S.k := by omega
  have hZ' : IsCubeUnion D.toSeqDom (gridSide D.toSeqDom (S.L ^ mc) m) Z := isCubeUnion_gridSide_succ D.toSeqDom hme hm1 hmT hZ
  have hWide := minimal_support_collar D.toSeqDom hm1 hmT hmk hmc hZ' hMesh
  have hQ : hS (derivedSeq D.toSeqDom hG P mc m hmk hmc Z) = h := by
    change (S.L - 1) / 2 = h
    omega
  by_cases hD : Nonempty (DerivedChart D.toSeqDom hG P mc m hmk hmc hm Z
      (restrictSupport (derivedReblock D.toSeqDom hG P mc m hmk hmc hm Z)
        (SeqDom.ef (derivedReblock D.toSeqDom hG P mc m hmk hmc hm Z) ⁻¹' Z) (U.cast D.size_eq_N0))
      (restrictSupport (derivedReblock D.toSeqDom hG P mc m hmk hmc hm Z)
        (SeqDom.ef (derivedReblock D.toSeqDom hG P mc m hmk hmc hm Z) ⁻¹' Z) (V.cast D.size_eq_N0)))
  · have hD' : Nonempty (DerivedChart D'.toSeqDom hG P mc m hmk hmc hm Z
        (restrictSupport (derivedReblock D'.toSeqDom hG P mc m hmk hmc hm Z)
          (SeqDom.ef (derivedReblock D'.toSeqDom hG P mc m hmk hmc hm Z) ⁻¹' Z) (U.cast D'.size_eq_N0))
        (restrictSupport (derivedReblock D'.toSeqDom hG P mc m hmk hmc hm Z)
          (SeqDom.ef (derivedReblock D'.toSeqDom hG P mc m hmk hmc hm Z) ⁻¹' Z) (V.cast D'.size_eq_N0))) :=
      hD.elim fun d ↦ ⟨SupportChart.toDerived (S := D'.toSeqDom) d.toSupport⟩
    obtain ⟨d, hd⟩ := derivedMinimiserOn_of_chart _ _ _ _ _ _ _ _ _ (Classical.choice hD)
    obtain ⟨d', hd'⟩ := derivedMinimiserOn_of_chart _ _ _ _ _ _ _ _ _ (Classical.choice hD')
    refine (congrFun (congrFun hd μ) x).trans (Eq.trans ?_ (congrFun (congrFun hd' μ) x).symm)
    exact congrFun (hmain (derivedSeq D.toSeqDom hG P mc m hmk hmc Z) hQ P hP hcond hm Z hMesh le_rfl hTor hWide _ _
      d.toSupport (SupportChart.toDerived (S := D.toSeqDom) d'.toSupport).toSupport hBl) ⟨(μ, x), hx⟩
  · have hD' : ¬ Nonempty (DerivedChart D'.toSeqDom hG P mc m hmk hmc hm Z
        (restrictSupport (derivedReblock D'.toSeqDom hG P mc m hmk hmc hm Z)
          (SeqDom.ef (derivedReblock D'.toSeqDom hG P mc m hmk hmc hm Z) ⁻¹' Z) (U.cast D'.size_eq_N0))
        (restrictSupport (derivedReblock D'.toSeqDom hG P mc m hmk hmc hm Z)
          (SeqDom.ef (derivedReblock D'.toSeqDom hG P mc m hmk hmc hm Z) ⁻¹' Z) (V.cast D'.size_eq_N0))) :=
      fun h' ↦ hD (h'.elim fun d ↦ ⟨SupportChart.toDerived (S := D.toSeqDom) d.toSupport⟩)
    exact (congrFun (congrFun (dite_eq_right hD) μ) x).trans (congrFun (congrFun (dite_eq_right hD') μ) x).symm

/-- **The condition (iv) of `def:pair-space` does not depend on the sequence of domains**: for the deviations with values in `𝔤^c`, the bounds
`eq:pair-space-derived` for one sequence are those for another sequence of the same scales and the same block size. The plaquettes of `Z^{∼-2}` and the six
plaquettes of its bonds are plaquettes of `Z`, where the derived configurations agree (`exists_derivedMinimiser_eq`). -/
theorem exists_derivedBounds_of (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C r : ℝ, 0 < c ∧ 0 < C ∧ 0 < r ∧ ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R'] (D : DomainSeq S e he R)
      (D' : DomainSeq S e he R'), S.L = 2 * h + 1 → ∀ (P : DerivedConstants hG D.toSeqDom.L), P.Good → GridCond c C r P →
      ∀ {mc : ℕ} (hmc : mc ≤ S.mT) (hm : P.m₁ ≤ mc), S.L * P.R₂ * S.L ^ P.m₁ ≤ S.L ^ mc → 10 * S.L ^ mc < S.L ^ S.mT → mc + 1 ≤ e →
      ∀ (j : ℕ) (X : Set (Tor (ellT S.L S.mT))) (α₀ : ℝ) (U V : Config N S.size),
        (∀ m (hmk : m ≤ S.k) (Z : Set (Tor (ellT S.L S.mT))), 1 ≤ m → m ≤ j → Z ⊆ X →
          IsCubeUnion D.toSeqDom (gridSide D.toSeqDom (S.L ^ e) (m - 1)) Z → ∀ b, derivedDeviation D.toSeqDom hG P mc m hmk hmc hm Z
            (restrictSupport (derivedReblock D.toSeqDom hG P mc m hmk hmc hm Z)
              (SeqDom.ef (derivedReblock D.toSeqDom hG P mc m hmk hmc hm Z) ⁻¹' Z) (U.cast D.size_eq_N0))
            (restrictSupport (derivedReblock D.toSeqDom hG P mc m hmk hmc hm Z)
              (SeqDom.ef (derivedReblock D.toSeqDom hG P mc m hmk hmc hm Z) ⁻¹' Z) (V.cast D.size_eq_N0)) b ∈ G.lieC) →
        DerivedBounds D.toSeqDom P mc hmc hm j X α₀ (U.cast D.size_eq_N0) (V.cast D.size_eq_N0) →
        DerivedBounds D'.toSeqDom P mc hmc hm j X α₀ (U.cast D'.size_eq_N0) (V.cast D'.size_eq_N0) := by
  obtain ⟨c, C, r, hc, hC, hr, hmain⟩ := exists_derivedMinimiser_eq G hG hGc hconn h hh
  refine ⟨c, C, r, hc, hC, hr, ?_⟩
  intro S e he R R' _ _ D D' hL P hP hcond mc hmc hm hMesh hTor hme j X α₀ U V hBl hD m hm1 hmj hmk Z hZX hZ
  obtain ⟨h₁, h₂, h₃⟩ := hD m hm1 hmj hmk Z hZX hZ
  refine ⟨h₁, h₂, ?_⟩
  have hside : 0 < gridSide D.toSeqDom (S.L ^ e) (m - 1) := gridSide_pos D.toSeqDom _ _
  have ha : 2 * a0 D.toSeqDom ≤ ((2 : ℕ) : ℝ) * gridSide D.toSeqDom (S.L ^ e) (m - 1) := by
    have h₄ : a0 D.toSeqDom ≤ sp S.L S.k (m - 1) := by
      have h₈ : sp S.L S.k 0 ≤ sp S.L S.k (m - 1) := D.toSeqDom.sp_mono (Nat.zero_le (m - 1))
      rwa [show a0 D.toSeqDom = sp S.L S.k 0 by rw [sp, pow_zero, one_mul]; rfl]
    have h₅ : (1 : ℝ) ≤ (S.L ^ e : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ S.L_pos
    have h₆ : sp S.L S.k (m - 1) ≤ ((S.L ^ e : ℕ) : ℝ) * sp S.L S.k (m - 1) :=
      le_mul_of_one_le_left (Lattices.sp_pos (k := S.k) S.L_pos (m - 1)).le h₅
    have h₇ : gridSide D.toSeqDom (S.L ^ e) (m - 1) = ((S.L ^ e : ℕ) : ℝ) * sp S.L S.k (m - 1) := rfl
    rw [h₇]
    push_cast at h₆ ⊢
    linarith only [h₄, h₆]
  -- the bounds pass between two configurations which agree on the bonds of `Z`
  have key : ∀ W W' : Config N (SequenceAverages.N0 D.toSeqDom), (∀ μ x, x ∈ SequenceOperators.bondsOf (fineSet D.toSeqDom Z) μ → W μ x = W' μ x) →
      ((∀ μ ν x, μ ≠ ν → PlaqIn (fineSet D.toSeqDom (tildeNeg D.toSeqDom (gridSide D.toSeqDom (S.L ^ e) (m - 1)) 2 Z)) μ ν x →
        hs (((plaq W μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ sp S.L S.k m / sp S.L S.k j * α₀ * (a0 D.toSeqDom / sp S.L S.k m) ^ 2) ∧
      (∀ μ x, x ∈ SequenceOperators.bondsOf (fineSet D.toSeqDom (tildeNeg D.toSeqDom (gridSide D.toSeqDom (S.L ^ e) (m - 1)) 2 Z)) μ →
        sp S.L S.k m ^ 3 * ‖current (aC D.toSeqDom) hG W μ x‖ ≤ sp S.L S.k m / sp S.L S.k j * α₀)) →
      ((∀ μ ν x, μ ≠ ν → PlaqIn (fineSet D.toSeqDom (tildeNeg D.toSeqDom (gridSide D.toSeqDom (S.L ^ e) (m - 1)) 2 Z)) μ ν x →
        hs (((plaq W' μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ sp S.L S.k m / sp S.L S.k j * α₀ * (a0 D.toSeqDom / sp S.L S.k m) ^ 2) ∧
      (∀ μ x, x ∈ SequenceOperators.bondsOf (fineSet D.toSeqDom (tildeNeg D.toSeqDom (gridSide D.toSeqDom (S.L ^ e) (m - 1)) 2 Z)) μ →
        sp S.L S.k m ^ 3 * ‖current (aC D.toSeqDom) hG W' μ x‖ ≤ sp S.L S.k m / sp S.L S.k j * α₀)) := by
    intro W W' hW hb
    have hag : ∀ μ ν x, PlaqIn (fineSet D.toSeqDom Z) μ ν x → SupportCont.BondsAgree W W' μ ν x := fun μ ν x hx ↦
      ⟨hW μ x ⟨hx.1, hx.2.1⟩, hW ν _ ⟨hx.2.1, hx.2.2.2⟩, hW μ _ ⟨hx.2.2.1, by rw [add_right_comm]; exact hx.2.2.2⟩, hW ν x ⟨hx.1, hx.2.2.1⟩⟩
    refine ⟨fun μ ν x hμν hx ↦ ?_, fun μ x hx ↦ ?_⟩
    · obtain ⟨a1, a2, a3, a4⟩ := hag μ ν x (hx.mono (Set.preimage_mono (tildeNeg_subset_of_pos D.toSeqDom hside 2 Z)))
      have hp : plaq W' μ ν x = plaq W μ ν x := by rw [plaq_eq, plaq_eq, a1, a2, a3, a4]
      rw [hp]
      exact hb.1 μ ν x hμν hx
    · rw [← SupportCont.current_local (aC D.toSeqDom) hG W W' μ x fun ν hν ↦
        ⟨hag _ _ _ (six_plaqIn_of_mem_tildeNeg hside ha hx.1 μ ν hν).1, hag _ _ _ (six_plaqIn_of_mem_tildeNeg hside ha hx.1 μ ν hν).2⟩]
      exact hb.2 μ x hx
  rintro W (rfl | rfl)
  · exact key _ _ (hmain D D' hL P hP hcond hmc hm hMesh hTor hme m hmk Z hm1 hZ U V (hBl m hmk Z hm1 hmj hZX hZ)) (h₃ _ (Or.inl rfl))
  · exact key _ _ (hmain D D' hL P hP hcond hmc hm hMesh hTor hme m hmk Z hm1 hZ U U fun b ↦
      Set.mem_of_eq_of_mem (congrFun (derivedDeviation_self _) b) (GaugeGroup.lie_subset_lieC G.zero_mem_lie)) (h₃ _ (Or.inr rfl))

end DomainSeq

end WilsonLoop

end CoreLean
