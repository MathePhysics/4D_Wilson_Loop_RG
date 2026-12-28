module

public import CoreLean.LIIk
public import CoreLean.CubeRealIdentity
public import CoreLean.NearOrbit
public import CoreLean.WilsonLoop.Lattice.ConfigHol
public import CoreLean.NearZone

@[expose] public section

/-! # `prop:near-pairs`, step 9b: the real points on a union of cubes

Proof of `prop:near-pairs`, "The condition (iv)": "At real data `e^{ia₀𝓗} = W^{w^{−1}}` is critical for `𝖲_j`; a form
on the bonds of `Z` with vanishing averages for the minimal sequence of `Z` of the order `m`, whose domains `Ω_l(Z)`
lie in `Z ⊂ □^{∼2}` and hence in `Ω_l(□₀)`, has vanishing averages for `𝖲_j`, as in the proof of
Proposition `prop:comparison`(i). So the restriction of `e^{ia₀𝓗}` to `Z` is critical for this sequence."

* `isCubeUnion_lower`, `cube0_isCubeUnion_lower`: a union of cubes of `π_n` is a union of cubes of `π_i`, `i ⩽ n`.
* `setDist_anti_left`, `minimalFirst_mono_set`, `minimalNext_mono_set`, `minimalDomain_mono_set`: the domains
  `Ω_l(X)` increase with `X`.
* `near_field_critical_real`: at real data `B` of the near chart, `e^{ia₀𝓗(B)}` is critical and regular for `𝖲_j`
  on `□₀` (as `cube_field_critical_real`, with the orbits of the moved data of `zone_chart_facts` at `□₀`).
* `zone_restrict_minimal`: a critical and regular configuration of `𝖲_j` on `□₀` is minimal on a union `Z ⊂ □₀` of
  cubes of `π_{m−1}` for the minimal sequence of `Z` of the order `m ⩽ j` (as `near_restrict_minimal`). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative
  MultiscaleAverages Logarithm BlockPaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A union of cubes of `π_n` is a union of cubes of `π_i` for `i ⩽ n`**: the side of `π_n` is `L^{n−i}` times
that of `π_i`, an odd factor (`isCubeUnion_refine`). -/
theorem isCubeUnion_lower (S : SeqDom) {n i : ℕ} (hnk : n ≤ S.k) (hi : i ≤ n) {X : Set (Tor (ellT S.L S.mT))}
    (hX : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) X) : IsCubeUnion S (gridSide S (S.L ^ S.mM) i) X := by
  obtain ⟨H, hH⟩ := (S.L_odd.pow : Odd (S.L ^ (n - i)))
  refine isCubeUnion_refine S (gridSide_pos S S.mM i)
    (by have := S.Lpos; positivity : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + i)))
    (ellT_eq_gridSide S (by have := S.mM_le; omega)) (H := H) ?_ hX
  have e : (2 * H + 1 : ℕ) = S.L ^ (n - i) := by omega
  have hp : (S.L : ℝ) ^ n = (S.L : ℝ) ^ (n - i) * (S.L : ℝ) ^ i := by
    rw [← pow_add]; congr 1; omega
  rw [e]
  simp only [gridSide, sp]
  push_cast
  rw [hp]
  ring

/-- **`□₀` is a union of cubes of `π_{j−1}`** for `1 ⩽ j ⩽ n + 1`. -/
theorem cube0_isCubeUnion_lower (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) : IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) (cube0 S n k) := by
  refine isCubeUnion_lower S (n := n) (by omega) (by omega) ?_
  obtain ⟨y, hy, e⟩ := isScaleCube_stepCube S n k
  unfold cube0
  rw [e]
  exact isCubeUnion_tildeIter S (isCubeUnion_scaleCube S (gridSide_pos S S.mM n) y hy) 5

/-- **`dist(A′, B) ⩽ dist(A, B)` for `A ⊂ A′`, `A` nonempty.** -/
theorem setDist_anti_left {p : ℝ} {A A' B : Set (Tor p)} (hAA' : A ⊆ A') (hA : A.Nonempty) :
    setDist A' B ≤ setDist A B := by
  rcases B.eq_empty_or_nonempty with hB | ⟨y, hy⟩
  · have e : ∀ C : Set (Tor p), {d | ∃ x ∈ C, ∃ y ∈ B, d = dist x y} = ∅ := fun C => by
      ext d; simp [hB]
    unfold setDist
    rw [e A', e A]
  · obtain ⟨x, hx⟩ := hA
    exact csInf_le_csInf ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact dist_nonneg⟩ ⟨dist x y, x, hx, y, hy, rfl⟩
      fun d ⟨x', hx', y', hy', hd⟩ => ⟨x', hAA' hx', y', hy', hd⟩

/-- **`Ω₁(X) ⊂ Ω₁(Y)` for `X ⊂ Y`.** -/
theorem minimalFirst_mono_set (S : SeqDom) (m₁ mc : ℕ) {X Y : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Y) :
    minimalFirst S m₁ mc X ⊆ minimalFirst S m₁ mc Y := by
  refine biUnion_subset_biUnion_left fun c hc => ⟨hc.1, hc.2.1.trans hXY, fun hY => ?_⟩
  have hX : Xᶜ.Nonempty := hY.mono (compl_subset_compl.2 hXY)
  exact (hc.2.2 hX).trans (setDist_anti_left (compl_subset_compl.2 hXY) hY)

/-- **`Ω_{n+1}` increases with `Ω_n`.** -/
theorem minimalNext_mono_set (S : SeqDom) (mc n : ℕ) {Ω Ω' : Set (Tor (ellT S.L S.mT))} (hΩ : Ω ⊆ Ω') :
    minimalNext S mc n Ω ⊆ minimalNext S mc n Ω' := by
  refine biUnion_subset_biUnion_left fun c hc => ⟨hc.1, hc.2.1.trans hΩ, fun hY => ?_⟩
  have hX : Ωᶜ.Nonempty := hY.mono (compl_subset_compl.2 hΩ)
  exact (hc.2.2 hX).trans_le (setDist_anti_left (compl_subset_compl.2 hΩ) hY)

/-- **The domains `Ω_l(X)` of the minimal sequences increase with `X`.** -/
theorem minimalDomain_mono_set (S : SeqDom) (m₁ mc : ℕ) {X Y : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Y) :
    ∀ i, minimalDomain S m₁ mc X i ⊆ minimalDomain S m₁ mc Y i := by
  intro i
  induction i with
  | zero => exact subset_rfl
  | succ i ih =>
    cases i with
    | zero => exact minimalFirst_mono_set S m₁ mc hXY
    | succ i => exact minimalNext_mono_set S mc (i + 1) ih

open Classical in
/-- **At real data of the near chart, `e^{ia₀𝓗(B)}` is critical and regular for `𝖲_j` on `□₀`** (see the module
documentation). -/
theorem near_field_critical_real (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    {a : ℝ} (ha : 0 < a) :
    ∃ r : ℝ, 0 < r ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (n : ℕ), n + 1 ≤ S.k → ∀ (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hj : j ≤ S.k), 1 ≤ j → j ≤ n + 1 →
    ∀ (c : NearChart S Q n k j hj) (B : LBond (nearT S Q n k j hj) → Mat), ‖B‖ ≤ r → (∀ cb, B cb ∈ G.lie) →
      ∃ α : ℝ, 0 ≤ α ∧ α ≤ a ∧
        SupportedCriticalField (nearT S Q n k j hj) hG (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          (restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearE (S := S) c B)) ∧
        SupportedRegularField (nearT S Q n k j hj) hG (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          (restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearE (S := S) c B)) α := by
  classical
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨δ, hδ, hCritG⟩ := exists_supportedCriticalField_gaugeSupportedConfig (N := N) hG hGc hconn
    R₀.three_le_L
  set L : ℝ := (R₀.L : ℝ) with hLdef
  have hL1 : (1 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast R₀.Lpos
  have hL2 : 0 < L ^ 2 := by positivity
  set cax : ℝ := L ^ 2 * min a δ with hcaxdef
  have hcax : 0 < cax := mul_pos hL2 (lt_min ha hδ)
  obtain ⟨cC, hcC, hCh⟩ := zone_chart_facts G hG hGc hconn R₀ P₀ hP₀ hcax (le_refl (0 : ℝ))
  have hCd := P₀.one_le_C_d
  have hε : 0 < P₀.C_d * (P₀.aV1' / P₀.C_d') :=
    mul_pos (zero_lt_one.trans_le hCd) (div_pos P₀.aV1'_pos P₀.C_d'_pos)
  refine ⟨min (2 * cC) (P₀.C_d * (P₀.aV1' / P₀.C_d') / 2), lt_min (by positivity) (by positivity), ?_⟩
  intro S Q hSL hSame hϱ hM n hn k j hj hj1 hjn c B hB hBr
  have e_Cd : Q.P.C_d = P₀.C_d := hSame.2.2.2.2.2.2.1
  have e_Cd' : Q.P.C_d' = P₀.C_d' := hSame.2.2.2.2.2.2.2.1
  have e_aV1' : Q.P.aV1' = P₀.aV1' := hSame.2.2.2.2.2.2.2.2.2.1
  have hSLr : (S.L : ℝ) = L := by rw [hLdef]; exact_mod_cast hSL
  have hSL0 : (0 : ℝ) < S.L := by rw [hSLr]; linarith
  obtain ⟨hcol, hRM, -⟩ := near_setting_facts R₀ P₀ hP₀ S Q hSL hSame hϱ hM hn k hj
  have hBl : ∀ cb, B cb ∈ G.lieC := fun cb => G.lie_subset_lieC (hBr cb)
  -- the chart's configuration at `B` is minimal for `e^{iB}V₀`
  have hBs : ‖B‖ < Q.P.C_d * cubeEps S Q := by
    have h1 := hB.trans (min_le_right _ _)
    rw [e_Cd]; unfold cubeEps; rw [e_aV1', e_Cd']
    linarith
  obtain ⟨-, -, hAll⟩ := c.move
  obtain ⟨-, -, -, -, -, -, -, -, hreal, -⟩ := hAll B hBs hBl
  obtain ⟨-, huG, -, hmin⟩ := hreal hBr
  -- the orbit of `e^{iB}V₀`
  have hOneG : LatticeKappa.IsGField G (fun _ _ => (1 : Matˣ) : Config N (SequenceAverages.N0 S)) :=
    fun _ _ => G.carrier.one_mem
  have hPlOne : ∀ μ ν y, μ ≠ ν → PlaqIn (fineSet S (cube0 S n k)) μ ν y →
      hs ((plaq (fun _ _ => (1 : Matˣ) : Config N (SequenceAverages.N0 S)) μ ν y : Mat) - 1) ≤
        0 * (a0 S / sp S.L S.k j) ^ 2 := fun μ ν y _ _ => by
    rw [plaq_one, Units.val_one, sub_self, zero_mul, CoreLean.SupportCont.hs_zero]
  obtain ⟨-, hOrbB⟩ := hCh S Q hSL hSame hϱ hM j hj1 hj (cube0 S n k) (cube0_isCubeUnion_lower S hn k hj1 hjn)
    (fun _ _ => 1) hOneG 0 (cC / S.L) le_rfl (div_pos hcC hSL0) (by rw [mul_zero]; exact hcC.le)
    (by rw [mul_div_cancel₀ _ hSL0.ne']) hPlOne
  have hBε : ‖B‖ ≤ 2 * ((S.L : ℝ) ^ 2 * 0) + 2 * (0 + 1) * ((S.L : ℝ) * (cC / S.L)) := by
    rw [mul_div_cancel₀ _ hSL0.ne']
    have := hB.trans (min_le_left _ _)
    linarith
  obtain ⟨α, hα, hαc, hOrb⟩ := hOrbB B hBε hBr
  have hTL : (((nearT S Q n k j hj).L : ℕ) : ℝ) = L := hSLr
  have hαa : α ≤ min a δ := by
    rw [hTL, hcaxdef] at hαc
    exact le_of_mul_le_mul_left hαc hL2
  -- regular and critical
  have hregC := regular_of_orbit_min (Q := derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) (P := Q.P)
    (hm := Q.m₁_le) hComplex hOrb _ hmin
  have hO := hOrb
  obtain ⟨-, -, -, -, hCrit⟩ := hO
  have hcritC := hCrit _ hmin
  -- `e^{ia₀𝓗} = 𝐂^{u^{−1}}`
  set u := principalAdmissibleTransformation (nearT S Q n k j hj) .mean
    (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj))
    (AverageHolo.moveC (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj)) (aC (nearT S Q n k j hj) • nearH c B)) with hudef
  have huinv : ∀ x, (u x)⁻¹ ∈ G.carrier := fun x => G.carrier.inv_mem (huG x)
  have hZ : restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearE (S := S) c B) =
      gaugeSupportedConfig (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (fun x => (u x)⁻¹)
        (restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          ((nearE (S := S) c B).gauge u)) := by
    have h1 : gaugeSupportedConfig (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
        (fun x => (u x)⁻¹) (restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          ((nearE (S := S) c B).gauge u)) =
        restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          (((nearE (S := S) c B).gauge u).gauge (fun x => (u x)⁻¹)) :=
      supportGauge_restrict (nearT S Q n k j hj) _ _ _
    rw [h1]
    congr 1
    funext μ x
    show _ = (u x)⁻¹ * (u x * nearE (S := S) c B μ x * (u (x + unit (SequenceAverages.N0 S) μ))⁻¹) *
      ((u (x + unit (SequenceAverages.N0 S) μ))⁻¹)⁻¹
    group
  refine ⟨α, hα, hαa.trans (min_le_left _ _), ?_, ?_⟩
  · rw [hZ]
    exact hCritG (S := nearT S Q n k j hj) hSL hRM hcol hα (hαa.trans (min_le_right _ _)) hregC hcritC _ huinv
  · rw [hZ]
    exact gauge_supported_regular (S := nearT S Q n k j hj) hG _ hComplex _ huinv _ hregC

open Classical in
/-- **A critical and regular configuration of `𝖲_j` on `□₀` is minimal on a union `Z ⊂ □₀` of cubes of `π_{m−1}`
for the minimal sequence of `Z` of the order `m ⩽ j`** (see the module documentation). -/
theorem zone_restrict_minimal (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ cK : ℝ, 0 < cK ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (n : ℕ), n + 1 ≤ S.k → ∀ (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hj : j ≤ S.k) (m : ℕ), 1 ≤ m →
    ∀ (hm : m ≤ j) (Z : Set (Tor (ellT S.L S.mT))), IsCubeUnion S (gridSide S (S.L ^ S.mM) (m - 1)) Z →
      Z ⊆ cube0 S n k →
    let TZ := derivedReblock S hG Q.P Q.mc m (hm.trans hj) Q.mc_le Q.m₁_le Z
    let Zf := SeqDom.ef TZ ⁻¹' Z
    ∀ (U' : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ cK → α ≤ Q.P.aV0 →
      SupportedCriticalField (nearT S Q n k j hj) hG (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
        (restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) U') →
      SupportedRegularField (nearT S Q n k j hj) hG (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
        (restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) U') α →
      SupportedMinimalField TZ hG Zf Q.P.aV0 (layerData TZ U') (restrictSupport TZ Zf U') ∧
        RetainedSupportedMinimalOrbitAt hG TZ Zf (layerData TZ U') Q.P.aV0
          (Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * α))) := by
  classical
  let h := hS R₀
  have hh : 1 ≤ h := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨c8, hc8, hReg⟩ := supported_regular_data_of_plaq G hGc h hh
  obtain ⟨cmem, hcmem, hMem⟩ := layerData_mem G hGc h hh
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  set L : ℝ := (R₀.L : ℝ) with hLdef
  have hL1 : (1 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast R₀.Lpos
  have hP₀' := hP₀
  obtain ⟨-, -, -, -, haV1, -, -⟩ := hP₀'
  refine ⟨min (min (c8 / L ^ 2) (cmem / L ^ 2)) (P₀.aV1 / (2 * L ^ 2)), lt_min (lt_min (by positivity)
    (by positivity)) (by positivity), ?_⟩
  intro S Q hSL hSame hϱ hM n hn k j hj m hm1 hm Z hZ hZ0 TZ Zf U' α hα hαK hαa hcrit hreg
  have e_aV1 : Q.P.aV1 = P₀.aV1 := hSame.2.2.2.2.1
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
  have hmk : m ≤ S.k := hm.trans hj
  -- the facts of `𝖲_j` on `□₀` and of the minimal sequence of `Z`
  obtain ⟨hcolY, hRMY, -⟩ := near_setting_facts R₀ P₀ hP₀ S Q hSL hSame hϱ hM hn k hj
  obtain ⟨hcolQ, hRMQ, hThQ, -, -, -, -, -, -, -, -, -, hOrbZ⟩ :=
    zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hm1 hmk hZ
  have hnest : ∀ i (x : Site (SequenceAverages.N0 S)), SeqDom.ef TZ x ∈ TZ.Ω i →
      SeqDom.ef (nearT S Q n k j hj) x ∈ (nearT S Q n k j hj).Ω i := by
    intro i x hx
    rcases le_or_gt i m with hi | hi
    · change SeqDom.ef TZ x ∈ (derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z).Ω i at hx
      change SeqDom.ef TZ x ∈ (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)).Ω i
      rw [minimalSeq_Ω hmk Q.mc_le hi] at hx
      rw [minimalSeq_Ω hj Q.mc_le (hi.trans hm)]
      exact minimalDomain_mono_set S _ _ hZ0 i hx
    · exfalso
      change SeqDom.ef TZ x ∈ (derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z).Ω i at hx
      rw [minimalSeq_Ω_of_lt hmk Q.mc_le hi] at hx
      exact hx
  -- the configuration `F = 𝐔'|_{□₀}` and its data on the sequence of `Z`
  set F := supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
    (restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) U') with hFdef
  have hFG : LatticeKappa.IsGField G F := by
    intro μ x
    simp only [hFdef]
    unfold supportedConfigValue
    split_ifs with hb
    · exact hreg.1 _
    · exact G.carrier.one_mem
  have hPlF : ∀ i μ ν x, μ ≠ ν → PlaqIn (TZ.ef ⁻¹' TZ.Ω i ∩ Zf) μ ν x →
      hs ((plaq F μ ν x : Mat) - 1) ≤ α * (a0 TZ / sp TZ.L TZ.k i) ^ 2 := by
    intro i μ ν x hμν hP
    by_cases hi : i ≤ m
    · have hik : i ≤ (nearT S Q n k j hj).k := (hi.trans hm).trans hj
      have hPY : PlaqIn (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k ∩ (nearT S Q n k j hj).toDomSeq.Ω i)
          μ ν x :=
        ⟨⟨hZ0 hP.1.2, hnest i _ hP.1.1⟩, ⟨hZ0 hP.2.1.2, hnest i _ hP.2.1.1⟩,
          ⟨hZ0 hP.2.2.1.2, hnest i _ hP.2.2.1.1⟩, ⟨hZ0 hP.2.2.2.2, hnest i _ hP.2.2.2.1⟩⟩
      exact (hreg.2 i hik).1 μ ν x hPY
    · exfalso
      have h0 := hP.1.1
      change SeqDom.ef TZ x ∈ (derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z).Ω i at h0
      rw [minimalSeq_Ω_of_lt hmk Q.mc_le (by omega)] at h0
      exact h0
  have hTQL : ((TZ.L : ℕ) : ℝ) = S.L := rfl
  have hdata := hReg TZ hThQ _ hcolQ hRMQ F hFG α hα (by rw [hTQL]; exact hα8) hPlF
  have hmem := hMem TZ hThQ _ hcolQ hRMQ F hFG α hα (by rw [hTQL]; exact hαm) hPlF
  -- the orbit on the sequence of `Z`
  have hOrbF := hOrbZ (layerData TZ F) (2 * ((TZ.L : ℝ) ^ 2 * α)) (by positivity) (by rw [hTQL]; exact hαv)
    hmem hdata
  have hagree : ∀ c ∈ retainedLayerBonds TZ (TZ.ef '' Zf), layerData TZ F c = layerData TZ U' c :=
    fun c hc => support_layerData_local TZ hcolQ hRMQ F U' (fun i x hx =>
      support_config_value_on (nearT S Q n k j hj) _ U' i x ⟨hZ0 hx.1, hZ0 hx.2⟩) c hc
  have hOrbU := orbit_congr hagree hOrbF
  rw [hTQL] at hOrbU
  -- the comparison
  have hBounds := baseBounds_of_restrict (nearT S Q n k j hj) _ U' hαa hreg
  have hcmp := retained_comparison_base_in_orbit (nearT S Q n k j hj) TZ hG hComplex rfl rfl rfl
    (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) Zf U' hcolY hcolQ hRMY hRMQ Q.P.aV0 _ hcrit hBounds
    (fun i x hx => hreg.1 ⟨(i, x), hx⟩) (fun i x hx => hnest i _ hx) (fun x hx => hZ0 hx) hOrbU
  exact ⟨hcmp.1, hOrbU⟩

end RetainedSmallField
end CoreLean

end
