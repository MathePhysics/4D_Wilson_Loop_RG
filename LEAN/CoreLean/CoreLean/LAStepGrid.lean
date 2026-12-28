module

public import CoreLean.BondForm
public import CoreLean.LACubeGaugeMono
public import CoreLean.LAStepCut
public import CoreLean.LAOpsTransport
public import CoreLean.LAStepObjs
public import CoreLean.LAConn4
public import CoreLean.LAPairTermsCongr
public import CoreLean.GridClose2
public import CoreLean.LAStepYFam
public import CoreLean.GridSupp
public import CoreLean.GridMk
public import CoreLean.LAGridExtend

@[expose] public section

/-! # The grid maps of the step

BALABAN_CORE.tex, `prop:localised-action`(ii), the grid maps (l. 11620): a grid map of `Z` onto `Z'` between two
settings of the step, extended to the neighbourhood `nearZ` of `Z` (`exists_extend`), which lies in `𝒪` with its image
in `𝒪'`, is a bundled setting of `lem:walk-locality-layers`, and the families of `H`, `H₀`, and `G̃` of the two settings
correspond there.
* `walkGridMap` : the grid map of the walk sequences.
* `StepGrid` : the second setting, its objects, and the grid map; `exists_stepGrid` : it exists; `StepGrid.W` : the
  bundled setting.
* `GridMaps.WGrid.transports` : the transports of the three families. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths WalkLocal BlockFormDirichlet PairConcrete RemainderLocal ParamExp WalkFamilies WalkBridge
  RetainedSmallField

variable {N : ℕ} [NeZero N]

/-- **The grid map of the walk sequences** of a grid map of two sequences, `m_w ≤ m_M`. -/
def walkGridMap {S S' : SeqDom} {n mw : ℕ} {X : Set (Site (SequenceAverages.N0 S))} (hmw : mw ≤ (oldSeq S n).mM)
    (hmw' : mw ≤ (oldSeq S' n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (hC' : RetainedBaseCells (oldSeq S' n) mw)
    (τ : GridMaps.GridMap S S' n X) :
    GridMaps.GridMap (walkSeq S n mw hmw hC) (walkSeq S' n mw hmw' hC') n X where
  map := τ.map
  σ := τ.σ
  isId := τ.isId
  id_spec := τ.id_spec
  lift := τ.lift
  v := τ.v
  corner := τ.corner
  side := τ.side
  lift_spec := τ.lift_spec
  lift_box := τ.lift_box
  side_lt := τ.side_lt
  v_dvd := fun h μ => (Int.natCast_dvd_natCast.2 (pow_dvd_pow S.L (show mw + n + 1 ≤ S.mM + n + 1 from
    Nat.add_le_add_right (Nat.add_le_add_right hmw _) _))).trans (τ.v_dvd h μ)
  map_spec := τ.map_spec

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}

/-- **The families of `H`, `H₀`, and `G̃` of the two settings of a bundled setting correspond on `𝔔_ΓX`**
(`lem:walk-locality-layers`), with the bounds of the family of `Y` in the two settings. -/
theorem _root_.CoreLean.GridMaps.WGrid.transports (W : GridMaps.WGrid) (hρd : ∀ j ≤ W.n, (W.Rd j : ℤ) + 2 * ((W.S.L ^ (W.mw + j) : ℕ) : ℤ) ≤ W.ρB j)
    {RW RX : ℕ} (hRW : 2 ≤ RW) (hRXW : RX ≤ RW) (γb : ℝ) (hG : G.LieInput) {γ ccube cE : ℝ} (hγ : 0 < γ) (hRX : 32 * W.T.L ≤ RX)
    (hRWX : RW ≠ RX) {β cΓ cΓ' : ℝ}
    (hsm : 2 * (RW + 9 + 1) * W.S.L ^ (W.mw + W.n) ≤ SequenceAverages.N0 W.T)
    (hsm' : 2 * ((RW + 9 + 1) * W.S.L ^ (W.mw + W.n)) < SequenceAverages.N0 W.T')
    (hY : ∃ (BY δY : ℝ) (b : TripleIdx (walkZ W.hD RW) (tωG W.hD hRW) (walkZ W.hD RW) → ℝ), 0 ≤ δY ∧
      IsWalkFamily G (dataKind W.T) (dataKind W.T) (Qu (hM := W.hM) (hR := W.hR) (N := N) G ccube) BY 2 δY (tωYB W.hD hRW) b
        (tKYB W.hme W.heM W.hD G hG hRW))
    (hY' : ∃ (BY δY : ℝ) (b : TripleIdx (walkZ W.hD' RW) (tωG W.hD' hRW) (walkZ W.hD' RW) → ℝ), 0 ≤ δY ∧
      IsWalkFamily G (dataKind W.T') (dataKind W.T') (Qu (hM := W.hM') (hR := W.hR') (N := N) G ccube) BY 2 δY
        (tωYB W.hD' hRW) b (tKYB W.hme W.heM' W.hD' G hG hRW)) :
    GridMaps.FamTransport W.τ W.hk W.transportD (W.transportF1L W.X)
      (QGamXT (hM := W.hM) (hR := W.hR) (N := N) G ccube cE RX cΓ RW W.n cΓ' γ β) (fun ω => ω.X) (fun ω => ω.X)
      (trip3W (tωP W.hD RW hRW) (walkZ W.hD RW) (tωM W.hD hRW hRXW)) (tKH W.hme W.heM W.hD G hG hRW hRXW γb)
      (trip3W (tωP W.hD' RW hRW) (walkZ W.hD' RW) (tωM W.hD' hRW hRXW)) (tKH W.hme W.heM' W.hD' G hG hRW hRXW γb) ∧
    GridMaps.FamTransport W.τ W.hk W.transportD (W.transportF1L W.X)
      (QGamXT (hM := W.hM) (hR := W.hR) (N := N) G ccube cE RX cΓ RW W.n cΓ' γ β) (fun ω => ω.X) (fun ω => ω.X)
      (trip3W (tωG W.hD hRW) (walkZ W.hD RW) (tωY W.hD hRW hRXW)) (tKH0 W.hme W.heM W.hD G hG hRW hRXW γb)
      (trip3W (tωG W.hD' hRW) (walkZ W.hD' RW) (tωY W.hD' hRW hRXW)) (tKH0 W.hme W.heM' W.hD' G hG hRW hRXW γb) ∧
    GridMaps.FamTransport W.τ W.hk (W.transportSrcL W.X) (W.transportF1L W.X)
      (QGamXT (hM := W.hM) (hR := W.hR) (N := N) G ccube cE RX cΓ RW W.n cΓ' γ β) (fun ω => ω.X) (fun ω => ω.X)
      (tωGt W.hD hRW hRXW) (tKGt W.hme W.heM W.hD G hG hRW hRXW γb)
      (tωGt W.hD' hRW hRXW) (tKGt W.hme W.heM' W.hD' G hG hRW hRXW γb) := by
  obtain ⟨BY, δY, b, hδY, hY⟩ := hY
  obtain ⟨BY', δY', b', hδY', hY'⟩ := hY'
  have h1 : ∀ T : SeqDom, 12 * T.L ≤ T.R → T.L ≤ T.R * T.L ^ T.mM := fun T h =>
    (show T.L ≤ T.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hBIW : W.BIWConv hG hRW γb RX ccube cE :=
    W.isq_pair hG γb hsm hsm' (by omega) (fun q r => qY_sub_qu (ccube := ccube) (cE := cE) (RX := RX) q r)
      (fun q r => qY_sub_qu (ccube := ccube) (cE := cE) (RX := RX) q r)
      (GridMaps.QY_corr (hM := W.hM) (hR := W.hR) (hM' := W.hM') (hR' := W.hR') W.hL G ccube cE RX)
      (h1 _ W.hR) (h1 _ W.hR') hδY hδY' hY hY'
  have hsub : ∀ q r, QGamXT (hM := W.hM) (hR := W.hR) (N := N) G ccube cE RX cΓ RW W.n cΓ' γ β q r ⊆
      QXT (hM := W.hM) (hR := W.hR) (N := N) G ccube cE RX γ β q r :=
    fun q r _ h => qGamXT_sub_qXT (by omega) hRWX q r h
  exact ⟨(W.famTransport_mwH hG hRW hRXW γb hγ hρd hsm hsm' hRX hBIW.1 hBIW.2).mono_dom hsub,
    (W.famTransport_mwH0 hG hRW hRXW γb hρd hsm hsm' hRX hBIW.1 hBIW.2).mono_dom fun q r _ h => (hsub q r h).1,
    (W.famTransport_tGt hG hRW hRXW γb hγ hρd hsm hsm' hRX hBIW (W.tKTm_supp hG hRW hRXW γb)).mono_dom hsub⟩

/-- **The data of a grid map of the step** (see the module documentation). -/
structure StepGrid (𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) {rM : ℝ} {F : WalkNums}
    {mw : ℕ} {hmw : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {hj : n < 𝒢.S.k}
    {hmw' : mw ≤ (oldSeq 𝒢'.S n).mM} {hC' : RetainedBaseCells (oldSeq 𝒢'.S n) mw} {hj' : n < 𝒢'.S.k}
    {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
    {ΩD : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢.S n mw hmw hC).L (WalkFamilies.walkSeq 𝒢.S n mw hmw hC).mT))} [Fact (𝒢.S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw hC ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
    {ΩD' : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').L (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').mT))} [Fact (𝒢'.S.IsWide ΩD')] (O' : StepObjs hG rM F hj' hmw' hC' ΩD' 𝒢'.Q 𝒢'.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) (Z : Set 𝒢.Tr) (Z' : Set 𝒢'.Tr) where
  τ : GridMaps.GridMap 𝒢.S 𝒢'.S n (GridMaps.nearZ 𝒢.S n Z)
  onto : τ.map '' fineSet 𝒢.S Z = fineSet 𝒢'.S Z'
  sub : ∀ x ∈ GridMaps.nearZ 𝒢.S n Z, 𝒢.S.ef x ∈ stepO 𝒢.S n
  sub' : ∀ x ∈ GridMaps.nearZ 𝒢.S n Z, 𝒢'.S.ef (τ.map x) ∈ stepO 𝒢'.S n
  RW_ge : 30 ≤ F.RW
  mw_ge : 4 ≤ mw
  RWM : (20 + 2 * F.RW) * 𝒢.S.L * 𝒢.S.L ^ mw ≤ 𝒢.S.L ^ 𝒢.S.mM
  L_ge : 28 ≤ R₀.L

/-- **The grid map of the statement gives the data of a grid map of the step**: its extension to the neighbourhood of
`Z` (`exists_extend`), whose sites and their images lie in the regions by the conditions on `Z` and `Z'`. -/
theorem exists_stepGrid (𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) {rM : ℝ} {F : WalkNums}
    {mw : ℕ} {hmw : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {hj : n < 𝒢.S.k}
    {hmw' : mw ≤ (oldSeq 𝒢'.S n).mM} {hC' : RetainedBaseCells (oldSeq 𝒢'.S n) mw} {hj' : n < 𝒢'.S.k}
    {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
    {ΩD : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢.S n mw hmw hC).L (WalkFamilies.walkSeq 𝒢.S n mw hmw hC).mT))} [Fact (𝒢.S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw hC ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
    {ΩD' : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').L (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').mT))} [Fact (𝒢'.S.IsWide ΩD')] (O' : StepObjs hG rM F hj' hmw' hC' ΩD' 𝒢'.Q 𝒢'.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) {Z : Set 𝒢.Tr} {Z' : Set 𝒢'.Tr}
    (τ : GridMaps.GridMap 𝒢.S 𝒢'.S n (fineSet 𝒢.S Z)) (hτ : MapsOnto 𝒢 𝒢' τ Z Z') (hZ : 𝒢.ZCond Z) (hZ' : 𝒢'.ZCond Z')
    (hRW : 30 ≤ F.RW) (hmw4 : 4 ≤ mw) (hRWM : (20 + 2 * F.RW) * 𝒢.S.L * 𝒢.S.L ^ mw ≤ 𝒢.S.L ^ 𝒢.S.mM)
    (hL : 28 ≤ R₀.L) :
    ∃ D : StepGrid 𝒢 𝒢' O O' Z Z', D.τ.σ = τ.σ ∧ ∀ x ∈ fineSet 𝒢.S Z, D.τ.map x = τ.map x := by
  have hLS : 𝒢'.S.L = 𝒢.S.L := 𝒢'.L_eq.trans 𝒢.L_eq.symm
  have hkS : 𝒢'.S.k = 𝒢.S.k := 𝒢'.k_eq.trans 𝒢.k_eq.symm
  have hMS : 𝒢'.S.mM = 𝒢.S.mM := 𝒢'.mM_eq.trans 𝒢.mM_eq.symm
  have hLp := 𝒢.S.Lpos
  have hL28 : 28 ≤ 𝒢.S.L := by rw [𝒢.L_eq]; exact hL
  have hM5 : 5 ≤ 𝒢.S.L ^ 𝒢.S.mM := by
    have h1 : 1 ≤ 𝒢.S.L ^ mw := Nat.one_le_pow _ _ hLp
    have h2 : 20 * 1 * 1 ≤ (20 + 2 * F.RW) * 𝒢.S.L * 𝒢.S.L ^ mw :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) h1
    omega
  have hN : ∀ S : SeqDom, n < S.k → SequenceAverages.N0 S =
      2 * S.L ^ (S.mT + S.k - (S.mM + (n + 1))) * (2 * Blocks.half S.L (S.mM + (n + 1)) + 1) := fun S hS => by
    have := S.mM_le
    rw [GridMaps.half_add, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega), SequenceAverages.N0_eq]
  have hcub : ∀ x ∈ fineSet 𝒢.S Z, _ := fun x hx => GridMaps.boxes_of_cubeUnion (S := 𝒢.S) (m := 𝒢.S.mM) (n := n + 1)
    (by rw [← GridMaps.gridSide_eq_piSide]; exact hZ.2.2.cubes) (by have := 𝒢.S.mM_le; omega) hx
  obtain ⟨τ₁, hσ₁, hτ₁⟩ := τ.exists_extend (h := Blocks.half 𝒢.S.L (𝒢.S.mM + (n + 1))) (r := 12 * 𝒢.S.L ^ (𝒢.S.mM + n) - 1)
    (hN 𝒢.S hj) (by rw [hN 𝒢'.S hj', hLS, hMS]) (by
      rw [GridMaps.half_add, ← add_assoc, pow_succ]
      have h1 : 𝒢.S.L ^ (𝒢.S.mM + n) * 28 ≤ 𝒢.S.L ^ (𝒢.S.mM + n) * 𝒢.S.L := Nat.mul_le_mul_left _ hL28
      have h2 : 1 ≤ 𝒢.S.L ^ (𝒢.S.mM + n) := Nat.one_le_pow _ _ hLp
      omega) (fun x hx => by
      obtain ⟨c, h1, h2, h3⟩ := hcub x hx
      exact ⟨c, fun μ => by rw [GridMaps.half_add]; exact h1 μ, h2, h3⟩)
  have hon : τ₁.map '' fineSet 𝒢.S Z = fineSet 𝒢'.S Z' := (Set.image_congr hτ₁).trans hτ
  refine ⟨⟨τ₁, hon, fun x hx => GridMaps.nearZ_sub_stepO hM5 hZ.2.2 hx, fun x hx => ?_, hRW, hmw4, hRWM, hL⟩, hσ₁, hτ₁⟩
  refine GridMaps.nearZ_sub_stepO (by rw [hLS, hMS]; exact hM5) hZ'.2.2 ?_
  obtain ⟨z, hz, hxz⟩ := hx
  refine ⟨τ₁.map z, hon ▸ Set.mem_image_of_mem _ hz, ?_⟩
  rw [τ₁.dinf_map ⟨z, hz, hxz⟩ (GridMaps.sub_nearZ 𝒢.S n Z hz), hLS, hMS]
  exact hxz

namespace StepGrid

variable {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {rM : ℝ} {F : WalkNums}
  {mw : ℕ} {hmw : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {hj : n < 𝒢.S.k}
  {hmw' : mw ≤ (oldSeq 𝒢'.S n).mM} {hC' : RetainedBaseCells (oldSeq 𝒢'.S n) mw} {hj' : n < 𝒢'.S.k}
  {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {ΩD : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢.S n mw hmw hC).L (WalkFamilies.walkSeq 𝒢.S n mw hmw hC).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw hC ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {ΩD' : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').L (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').mT))} [Fact (𝒢'.S.IsWide ΩD')] {O' : StepObjs hG rM F hj' hmw' hC' ΩD' 𝒢'.Q 𝒢'.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {Z : Set 𝒢.Tr} {Z' : Set 𝒢'.Tr}
  (D : StepGrid 𝒢 𝒢' O O' Z Z')

include D

omit D in
lemma L_same (𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) : 𝒢'.S.L = 𝒢.S.L :=
  𝒢'.L_eq.trans 𝒢.L_eq.symm

omit D in
lemma k_same (𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) : 𝒢'.S.k = 𝒢.S.k :=
  𝒢'.k_eq.trans 𝒢.k_eq.symm

omit D in
lemma mM_same (𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) : 𝒢'.S.mM = 𝒢.S.mM :=
  𝒢'.mM_eq.trans 𝒢.mM_eq.symm

lemma RWM' : (20 + 2 * F.RW) * 𝒢'.S.L * 𝒢'.S.L ^ mw ≤ 𝒢'.S.L ^ 𝒢'.S.mM := by
  rw [L_same 𝒢 𝒢', mM_same 𝒢 𝒢']; exact D.RWM

/-- The bundled setting of `WGrid.ofSetting`. -/
def base : GridMaps.WGrid :=
  GridMaps.WGrid.ofSetting 𝒢.S 𝒢'.S n hj (k_same 𝒢 𝒢') (L_same 𝒢 𝒢') mw hmw hmw' hC hC'
    (le_trans (by norm_num) 𝒢.step.sep) (le_trans (by norm_num) 𝒢'.step.sep) O.hM O.hR O'.hM O'.hR Fact.out Fact.out O.hD O'.hD
    (GridMaps.nearZ 𝒢.S n Z)
    (walkGridMap hmw hmw' hC hC' D.τ) D.sub D.sub' F.e F.m' F.hme
    O.heM O'.heM F.RW D.RW_ge D.RWM 𝒢.wide D.RWM' 𝒢'.wide (by have := D.L_ge; rw [𝒢.L_eq]; omega) D.mw_ge

/-- **The bundled setting of a grid map of the step**: `base` with its data written out. -/
@[reducible] def W : GridMaps.WGrid where
  S := 𝒢.S
  S' := 𝒢'.S
  n := n
  hn := hj
  hn' := hj'
  hk := k_same 𝒢 𝒢'
  hL := L_same 𝒢 𝒢'
  hjk := D.base.hjk
  mw := mw
  hmw := hmw
  hmw' := hmw'
  hC := hC
  hC' := hC'
  hR4 := D.base.hR4
  hR4' := D.base.hR4'
  hMw := D.base.hMw
  hMw' := D.base.hMw'
  hmw4 := D.mw_ge
  hM := O.hM
  hR := O.hR
  hM' := O'.hM
  hR' := O'.hR
  ΩD := ΩD
  ΩD' := ΩD'
  hWd := Fact.out
  hWd' := Fact.out
  hD := O.hD
  hD' := O'.hD
  X := GridMaps.nearZ 𝒢.S n Z
  τ := walkGridMap hmw hmw' hC hC' D.τ
  hcorr := D.base.hcorr
  hOcorr := D.base.hOcorr
  hDcorr := D.base.hDcorr
  hDstep := D.base.hDstep
  hsm := D.base.hsm
  hsm' := D.base.hsm'
  hsm40 := D.base.hsm40
  hsm40' := D.base.hsm40'
  e := F.e
  m' := F.m'
  hme := F.hme
  heM := O.heM
  heM' := O'.heM
  ρB := D.base.ρB
  Rd := D.base.Rd
  R := D.base.R
  hρB := D.base.hρB
  hρB3 := D.base.hρB3
  hρB9 := D.base.hρB9
  hρB10 := D.base.hρB10
  hNB := D.base.hNB
  hNB' := D.base.hNB'
  hRR := D.base.hRR
  hsmall := D.base.hsmall
  hsmall' := D.base.hsmall'
  hRd := D.base.hRd
  hpu := D.base.hpu
  hlb := D.base.hlb
  hlb' := D.base.hlb'

lemma hρd : ∀ j ≤ D.W.n, (D.W.Rd j : ℤ) + 2 * ((D.W.S.L ^ (D.W.mw + j) : ℕ) : ℤ) ≤ D.W.ρB j :=
  GridMaps.WGrid.hρd_of D.W (fun _ => rfl) (fun _ => rfl)

end StepGrid
end RetainedUnit
end CoreLean
