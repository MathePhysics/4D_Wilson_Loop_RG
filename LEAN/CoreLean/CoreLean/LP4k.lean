module

public import CoreLean.P3B15
public import CoreLean.LP3e
public import CoreLean.LP5k
public import CoreLean.LP4c
public import CoreLean.LP4j

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4k: a critical configuration of `𝖲_Y` is minimal for `𝖲_□` on `□₀`

`prop:comparison`(i) (`retained_comparison_base_in_orbit`) with the sequence `𝖲_Y`, the support `Y`, and the minimal
sequence `𝖲_□` of `□₀`, for a configuration `𝐔'` which is supported-critical for `𝖲_Y` and whose restriction to `Y` is
regular with a small `α ≤ a^v_0`. The data of `𝐔'` on `𝖲_□` are regular with `2L²α` (`supported_regular_data_of_plaq`,
the plaquettes of `□₀` in the domain `j` of `𝖲_□` lying in the domain `j` of `𝖲_Y`), so that the orbit clause of `P₀`
applies on `𝖲_□`.
* `cube_restrict_minimal`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The restriction to `□₀` is minimal** (see the module documentation). -/
theorem cube_restrict_minimal (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ cK : ℝ, 0 < cK ∧ ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → (hn : n < S.k) → S.Ω (n + 2) = ∅ → (h27 : 27 ≤ S.R) → (hmc : Q.mc ≤ S.mM) →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ Y : Set (Tor (ellT S.L S.mT)), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
  ∀ Ys : Set (Tor (ellT S.L S.mT)), LayerSupport S Y Ys →
    ∀ (l : ℕ), 1 ≤ l → l ≤ n + 1 → ∀ (hl : l ≤ S.k) (Qc : Set (Tor (ellT S.L S.mT))), IsScaleCube S (l - 1) Qc →
      tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 8 Qc ⊆ S.Ω l →
      tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 5 Qc ⊆ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y →
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Ys
    let Q0 := tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 5 Qc
    let TQ := derivedReblock S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0
    let Xf := SeqDom.ef TQ ⁻¹' Q0
    ∀ (U' : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ cK → α ≤ Q.P.aV0 →
      SupportedCriticalField TY hG Yf (restrictSupport TY Yf U') →
      SupportedRegularField TY hG Yf (restrictSupport TY Yf U') α →
      SupportedMinimalField TQ hG Xf Q.P.aV0 (layerData TQ U') (restrictSupport TQ Xf U') ∧
      RetainedSupportedMinimalOrbitAt hG TQ Xf (layerData TQ U') Q.P.aV0 (Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * α))) := by
  classical
  let h := hS R₀
  have hh : 1 ≤ h := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨c8, hc8, hReg⟩ := supported_regular_data_of_plaq G hGc h hh
  obtain ⟨cmem, hcmem, hMem⟩ := layerData_mem G hGc h hh
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hP₀' := hP₀
  obtain ⟨-, -, hR₂, -, haV1, -, hOrb⟩ := hP₀'
  set L : ℝ := (R₀.L : ℝ) with hLdef
  have hL1 : (1 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast R₀.Lpos
  refine ⟨min (min (c8 / L ^ 2) (cmem / L ^ 2)) (P₀.aV1 / (2 * L ^ 2)), lt_min (lt_min (by positivity)
    (by positivity)) (by positivity), ?_⟩
  intro S n Q hSL hSame hϱ hn hS2 h27 hmc hM Y hY Ys hYs l hl1 hln hl Qc hQc h8 h5 SY TY Yf Q0 TQ Xf U' α hα hαK hαa hcrit hreg
  have e_m₁ : Q.P.m₁ = P₀.m₁ := hSame.1
  have e_R₂ : Q.P.R₂ = P₀.R₂ := hSame.2.2.1
  have e_aV0 : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
  have e_aV1 : Q.P.aV1 = P₀.aV1 := hSame.2.2.2.2.1
  have e_B₃ : Q.P.B₃ = P₀.B₃ := hSame.2.2.2.2.2.1
  have hSLr : (S.L : ℝ) = L := by rw [hLdef]; exact_mod_cast hSL
  have hL2 : 0 < L ^ 2 := by positivity
  have hα8 : (S.L : ℝ) ^ 2 * α ≤ c8 := by
    rw [hSLr]
    have := hαK.trans ((min_le_left _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ hL2, mul_comm] at this
  have hαm : (S.L : ℝ) ^ 2 * α ≤ cmem := by
    rw [hSLr]
    have := hαK.trans ((min_le_left _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ hL2, mul_comm] at this
  have hαv : 2 * ((S.L : ℝ) ^ 2 * α) ≤ Q.P.aV1 := by
    rw [hSLr, e_aV1]
    have := hαK.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L ^ 2)] at this
    linarith
  -- the facts of `𝖲_Y` and `𝖲_□`
  obtain ⟨hcolY, hRMY, -, -, hmM2, -⟩ := setting_facts G hG R₀ P₀ hP₀ S n Q hSL hSame hϱ hn h27 hmc hM Y Ys hY hYs
  have hR₂2 : 2 ≤ Q.P.R₂ := by rw [e_R₂]; exact le_trans (by norm_num) (le_trans (Nat.le_add_left 6 _) hR₂)
  obtain ⟨hcolQ, hRMQ, hempty⟩ := cube_seq_facts S Q hR₂2 hM hϱ hl1 hl hQc
  obtain ⟨hMesh, -, -, hmcM, hTor, hR₂TQ⟩ := pairSetting_geometry Q hR₂2 hM hϱ
  have hnest := cube_nest S n Q hn hS2 h27 hmc hM Y hl1 hln hl h8 h5
  have hThQ : hS TQ = h := by change (S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have hgs : 0 < gridSide S (S.L ^ S.mM) n := gridSide_pos S S.mM n
  have hMpos : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
  have hQY : Q0 ⊆ Ys := fun z hz => hYs.mem_of_omega hl1
    (tildeNeg_subset S hgs hMpos hp Y (tilde_tildeNeg_two S hgs hMpos hp Y (Or.inl (h5 hz))))
    (h8 (tildeIter_mono S _ Qc (by norm_num) hz))
  -- the configuration `F = 𝐔'|_Y` and its data on `𝖲_□`
  set F := supportedConfigValue TY Yf (restrictSupport TY Yf U') with hFdef
  have hFG : LatticeKappa.IsGField G F := by
    intro μ x
    simp only [hFdef]
    unfold supportedConfigValue
    split_ifs with hb
    · exact hreg.1 _
    · exact G.carrier.one_mem
  have hPlF : ∀ i μ ν x, μ ≠ ν → PlaqIn (TQ.ef ⁻¹' TQ.Ω i ∩ Xf) μ ν x →
      hs ((plaq F μ ν x : Mat) - 1) ≤ α * (a0 TQ / sp TQ.L TQ.k i) ^ 2 := by
    intro i μ ν x hμν hP
    by_cases hi : i ≤ l
    · have hik : i ≤ TY.k := hi.trans hl
      have hPY : PlaqIn (Yf ∩ TY.toDomSeq.Ω i) μ ν x :=
        ⟨⟨hQY hP.1.2, hnest i _ hP.1.1⟩, ⟨hQY hP.2.1.2, hnest i _ hP.2.1.1⟩,
          ⟨hQY hP.2.2.1.2, hnest i _ hP.2.2.1.1⟩, ⟨hQY hP.2.2.2.2, hnest i _ hP.2.2.2.1⟩⟩
      exact (hreg.2 i hik).1 μ ν x hPY
    · exfalso
      have h0 := hP.1.1
      rw [mem_preimage, show TQ.Ω i = ∅ from hempty i (by omega)] at h0
      exact h0
  have hTQL : ((TQ.L : ℕ) : ℝ) = S.L := rfl
  have hdata := hReg TQ hThQ Xf hcolQ hRMQ F hFG α hα (by rw [hTQL]; exact hα8) hPlF
  have hmem := hMem TQ hThQ Xf hcolQ hRMQ F hFG α hα (by rw [hTQL]; exact hαm) hPlF
  -- the orbit on `𝖲_□`
  have hWideQ : RetainedSupportWideCollar TQ P₀.m₁ P₀.R₂ Q0 := by
    have hX := cube_isCubeUnion S (by omega : Q.mc ≤ S.mM) hQc 5
    have hW := minimal_support_collar S (m₁ := Q.P.m₁) (by omega : 1 ≤ S.mM - Q.mc + (l - 1))
      (by have := S.mM_le; omega) hl Q.mc_le hX hMesh
    rw [← e_m₁, ← e_R₂]
    exact hW
  have hTorQ : 10 * TQ.L ^ TQ.mM < TQ.L ^ TQ.mT := by
    change 10 * S.L ^ Q.P.m₁ < S.L ^ S.mT
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right S.Lpos Q.m₁_le)) hTor
  have hOrbF := hOrb TQ hSL (by rw [← e_m₁]; rfl) (by rw [← e_R₂]; exact hR₂TQ) hTorQ Q0 hWideQ (layerData TQ F)
    (2 * ((TQ.L : ℝ) ^ 2 * α)) (by positivity) (by rw [hTQL, ← e_aV1]; exact hαv) hmem hdata
  rw [← e_aV0, ← e_B₃] at hOrbF
  have hagree : ∀ c ∈ retainedLayerBonds TQ (TQ.ef '' Xf), layerData TQ F c = layerData TQ U' c :=
    fun c hc => support_layerData_local TQ hcolQ hRMQ F U' (fun i x hx =>
      support_config_value_on TY Yf U' i x ⟨hQY hx.1, hQY hx.2⟩) c hc
  have hOrbU := orbit_congr hagree hOrbF
  -- the comparison
  have hBounds := baseBounds_of_restrict TY Yf U' hαa hreg
  have hcmp := retained_comparison_base_in_orbit TY TQ hG hComplex rfl rfl rfl Yf Xf U' hcolY hcolQ hRMY hRMQ
    Q.P.aV0 _ hcrit hBounds (fun i x hx => hreg.1 ⟨(i, x), hx⟩) (fun j x hx => hnest j _ hx) (fun x hx => hQY hx)
    hOrbU
  exact ⟨hcmp.1, hOrbU⟩

end RetainedSmallField
end CoreLean

end
