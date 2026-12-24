module

public import CoreLean.RetainedCubePairSetting
public import CoreLean.RetainedBasePairSetting
public import CoreLean.RetainedPlaquetteFieldsReblock

@[expose] public section

/-! # `lem:cube-setting` for the local sequence of a cube regarded with the block size `M_sf`

BALABAN_CORE.tex, `def:walk-cubes`(ii) (l. 2429): the local sequence of `X = □̃^r` has the block size `M₀`; by
`lem:cube-small-field`(ii) (l. 2493) "as a sequence with the block size `M_sf`" it has the separation
`R₀M₀/M_sf ≥ R_sf`, and `lem:cube-setting` (l. 6136) applies to it in that form. The local sequence with `M₀ = L^{m'}`
is `cubeLoc (m' := m')`; regarded with `M_sf = L^{m_sf}`, `m_sf ≤ m'`, it is `retainedBaseReblock (cubeLoc …) m_sf`
(`retained_base_cells`: its domains are unions of the finer cells), with the same domains, lattice and product
`RM = L^e`, and the separation `L^{e-m_sf}`.

* `cubeTR`: the local sequence of `□̃^r` regarded with the block size `L^m`, `m ≤ m'`.
* `retained_cube_pair_setting_reblock`: the conclusions of `retained_cube_pair_setting` at `cubeTR` for every
  `m_sf ≤ m'` (the proof of that theorem, whose two uses of `m' = m_sf` — the separation `R_sf ≤ R` and the small-gauge
  alternative `m_sf ≤ m_M` — hold for the reblock). -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SFBounds WalkBridge
  SmallFieldBlocks BlockFormDirichlet SFBox PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

omit [NeZero N] in
/-- **The local sequence of `□̃^r` regarded with the block size `L^m`**, `m ≤ m'` (`lem:cube-small-field`(ii)). -/
abbrev cubeTR (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' r : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM) {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q)
    {m : ℕ} (hm : m ≤ m') : SeqDom :=
  retainedBaseReblock (cubeLoc hM hR hme heM (r := r) hq).toSeqDom m hm (retained_base_cells hm)

omit [NeZero N] in
/-- The product `RM` of the reblocked local sequence is `L^e`. -/
lemma cubeTR_product (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' r : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM) {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q)
    {m : ℕ} (hm : m ≤ m') :
    (cubeTR hM hR hme heM (r := r) hq hm).R * (cubeTR hM hR hme heM (r := r) hq hm).L ^
      (cubeTR hM hR hme heM (r := r) hq hm).mM = S.L ^ e := by
  have h := RetainedVariational.retained_plaquette_reblock_product
    (cubeLoc hM hR hme heM (r := r) hq).toSeqDom hm (retained_base_cells hm)
  refine h.trans ?_
  change S.L ^ (e - m') * S.L ^ m' = S.L ^ e
  rw [← pow_add]
  congr 1
  omega

/-- **`lem:cube-setting` at the local sequence regarded with the block size `M_sf`**: for every `m' ≥ m_sf`, the
conclusions of `retained_cube_pair_setting` hold at `cubeTR … m_sf` (core l. 6136–6145, with `lem:cube-small-field`(ii),
l. 2493). -/
theorem retained_cube_pair_setting_reblock {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (P : RetainedPropagatorCorollaryParameters S.L) (cPair cAvg c₆ cS θ ϱ : ℝ) (hcAvg : 0 < cAvg)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' r : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    (hm : P.size.m_sf ≤ m') (hr : r ≤ 4)
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q)
    (ΩD : Set Torus) (hWide : S.IsWide ΩD) (hTorus : 16 ≤ ellT S.L S.mT) :
    let T := cubeTR hM hR hme heM (r := r) hq hm
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := r) hq ΩD
    let Q := tcube S q.1 (cubeC hM hR (q := q)) (r + 5)
    max ((P.size.R_sf : ℝ) * (S.L : ℝ)^P.size.m_sf)
      (max ϱ (max (4 * (S.L : ℝ)^2) (T.toContSeq.r1 (1 / 2) (θ / 2)))) ≤ (S.L : ℝ)^e →
    ∀ (U : Cfg) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ →
      α + α₁ ≤ retainedCubePairCutoff P N cPair cAvg c₆ cS →
      SmallOn G S q.1 Q U α α₁ →
      (∀ x ∈ nearD T (T.ef ⁻¹' Ω), ∀ z, Blocks.dinf z x ≤ 2 → z ∈ Q) ∧
      ∃ (B : Forms) (u : Fine → Matˣ),
        let U' : Config N (SequenceAverages.N0 T) := RelativeAverage.oneC.gauge u
        let X : Form1 N (SequenceAverages.N0 T) := AdF1 u B
        let V := AverageHolo.moveC U' (truncD T (T.ef ⁻¹' Ω) X)
        (∀ x, u x ∈ G.carrier) ∧ (∀ μ x, B μ x ∈ G.lieC) ∧
        (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q →
          U μ x = (AverageHolo.moveC U' X) μ x ∧
          (S.L : ℝ)^(q.1 : ℕ) * ‖B μ x‖ ≤ 9 * (α + α₁)) ∧
        (∀ μ ν x, x ∈ Q → x + unit _ μ ∈ Q → x + unit _ ν ∈ Q →
          x + unit _ μ + unit _ ν ∈ Q →
          ((S.L : ℝ)^(q.1 : ℕ))^2 * ‖B ν (x + unit _ μ) - B ν x‖ ≤ 18 * (α + α₁)) ∧
        (∀ μ x, x ∈ nearD T (T.ef ⁻¹' Ω) → U μ x = V μ x) ∧
        RetainedPairBackgroundSetting (S := T) G Ω U' X P cPair cAvg c₆ cS θ ϱ 0
          (18 * (S.L : ℝ)^2 * (α + α₁)) 0 ∧
        ∀ J : Form1 N (SequenceAverages.N0 T), ∀ β γ : ℝ,
          RetainedPairDivergenceSetting (S := T) G V J β γ →
          RetainedPairSetting (S := T) G Ω U' X J P cPair cAvg c₆ cS θ ϱ 0
            (18 * (S.L : ℝ)^2 * (α + α₁)) 0 β γ := by
  classical
  intro T Ω Q hRM U α α₁ hα hα₁ hCut hOn
  let T0 := (cubeLoc hM hR hme heM (r := r) hq).toSeqDom
  have ht : T.mM = P.size.m_sf := rfl
  have he : 2 ≤ e := by
    have := P.size.m_sf_two
    omega
  have hProd : ((T.R * T.L ^ T.mM : ℕ) : ℝ) = (S.L : ℝ)^e := by
    exact_mod_cast cubeTR_product hM hR hme heM (r := r) hq hm
  have hWideT : T.IsWide Ω := cube_small_field_clipped_isWide hM hR hme heM hq he hr hWide
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLpos : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hSepSF : P.size.R_sf ≤ T.R := by
    have h := (le_max_left _ _).trans hRM
    rw [← hProd, Nat.cast_mul, Nat.cast_pow, ht] at h
    change (P.size.R_sf : ℝ) * (S.L : ℝ)^P.size.m_sf ≤
      (T.R : ℝ) * (S.L : ℝ)^P.size.m_sf at h
    exact_mod_cast (le_of_mul_le_mul_right h (pow_pos hLpos _))
  have hRM' : max ϱ (max (4 * (T.L : ℝ)^2) (T.toContSeq.r1 (1 / 2) (θ / 2))) ≤
      ((T.R * T.L^T.mM : ℕ) : ℝ) := by
    rw [hProd]
    exact (le_max_right _ _).trans hRM
  have hSmall : α + α₁ ≤ 1 / 32 :=
    ((hCut.trans (min_le_left _ _)).trans (min_le_left _ _)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  let αT := 18 * (S.L : ℝ)^2 * (α + α₁)
  have hαT : 0 ≤ αT := by dsimp only [αT]; positivity
  have hCutT : αT ≤ retainedRegularSettingCutoff (S := T) P N cPair cAvg c₆ cS := by
    have h := (le_div_iff₀ (mul_pos (by norm_num) (pow_pos hLpos 2))).mp
      ((hCut.trans (min_le_right _ _)).trans (min_le_left _ _))
    exact (mul_comm _ _).le.trans h
  obtain ⟨B, u, hu, hB, hGauge, hVal, hDiff⟩ := small_field_B G hG hα hα₁ hSmall hOn
  let U' : Config N (SequenceAverages.N0 T) := RelativeAverage.oneC.gauge u
  let X : Form1 N (SequenceAverages.N0 T) := AdF1 u B
  have hFrame : (cfgX B).gauge u = AverageHolo.moveC U' X := by
    have hCfg : AverageHolo.moveC (RelativeAverage.oneC : Cfg) B = cfgX B := by
      funext μ x
      simp only [AverageHolo.moveC, RelativeAverage.oneC, cfgX, mul_one]
    exact (congrArg (fun V : Cfg => V.gauge u) hCfg).symm.trans
      (RelativeAverage.moveC_gauge (RelativeAverage.oneC : Cfg) u B).symm
  have hGeo : RetainedPairSettingGeometry (S := T) G Ω U' P θ ϱ :=
    ⟨hWideT, hSepSF, hRM', hTorus, Or.inr ⟨ht.ge, u, hu, rfl⟩⟩
  have hU' : LatticeKappa.IsGField G U' := by
    intro μ x
    change u x * 1 * (u (x + unit (SequenceAverages.N0 T) μ))⁻¹ ∈ G.carrier
    rw [mul_one]
    exact G.carrier.mul_mem (hu x) (G.carrier.inv_mem (hu (x + unit _ μ)))
  have hRegZero : T.toDomSeq.RegWide G T.mM U' 0 (dirichletRegularSites T Ω) :=
    regWide_gauge_of_mem
      (retained_landau_regWide_restrict (S := T) Ω RelativeAverage.oneC 0
        (RetainedGauge.regWide_oneC T G 0 le_rfl)) u hu
  have hRegB0 := cube_small_field_clipped_reg hM hR hme heM (r := r) hq ΩD
    (add_nonneg hα hα₁) hVal (fun i j x hx hi hj hij => hDiff j i x hx hi hj hij)
  have hRegB : RegCovFieldOn T (nearD T (T.ef ⁻¹' Ω)) RelativeAverage.oneC B αT :=
    ⟨fun i μ x hx h₀ h₁ => hRegB0.value i μ x hx h₀ h₁,
      fun i μ ν x hx hx' h₀ h₁ h₂ h₃ => hRegB0.difference i μ ν x hx hx' h₀ h₁ h₂ h₃⟩
  have hRegX : RegCovFieldOn T (nearD T (T.ef ⁻¹' Ω)) U' X αT :=
    regCovFieldOn_gauge_of_mem hRegB u hu
  have hX (i : Fin 4) (x : Site (SequenceAverages.N0 T)) (_ : x ∈ nearD T (T.ef ⁻¹' Ω)) :
      X i x ∈ G.lieC :=
    RelativeAverage.Ad_mem_lieC_of_mem G (hu x) (hB i x)
  have hSetting := (retained_regular_pair_setting (S := T) hG hGc hconn P
    cPair cAvg c₆ cS θ ϱ hcAvg Ω U' hGeo hU' 0 le_rfl hRegZero X αT hαT hX hRegX
    (by simpa only [mul_zero, zero_add] using hCutT)).1
  have hBackground :
      RetainedPairBackgroundSetting (S := T) G Ω U' X P cPair cAvg c₆ cS θ ϱ 0 αT 0 := by
    simpa only [mul_zero] using hSetting
  have hNear : ∀ x ∈ nearD T (T.ef ⁻¹' Ω), ∀ z, Blocks.dinf z x ≤ 2 → z ∈ Q :=
    cube_small_field_clipped_near hM hR hme heM (r := r) hq ΩD
  have hUntruncated (i : Fin 4) (x : Fine) (hx : x ∈ Q) (hx' : x + unit _ i ∈ Q) :
      U i x = (AverageHolo.moveC U' X) i x :=
    (hGauge i x hx hx').trans (congrFun (congrFun hFrame i) x)
  refine ⟨hNear, B, u, hu, hB,
    (fun i x hx hx' => ⟨hUntruncated i x hx hx', hVal i x hx hx'⟩),
    (fun i j x hx hi hj hij => hDiff i j x hx hj hi hij), ?_, hBackground,
    fun _ _ _ hJ => ⟨hBackground, hJ⟩⟩
  intro i x hx
  have hx₀ := hNear x hx x ((dinf_self'' T x).le.trans (by decide))
  have hx₁ := hNear x hx (x + unit _ i) ((dinf_add_unit x i).trans (by decide))
  have hTr : truncD T (T.ef ⁻¹' Ω) X i x = X i x := truncD_of_mem hx
  change U i x = expU (Complex.I • truncD T (T.ef ⁻¹' Ω) X i x) * U' i x
  rw [hTr]
  exact hUntruncated i x hx₀ hx₁

end

end CoreLean.WalkLocal
