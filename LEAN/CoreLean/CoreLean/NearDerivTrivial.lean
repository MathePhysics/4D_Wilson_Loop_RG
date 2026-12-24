module

public import CoreLean.NearDerivBase
public import CoreLean.NearReal
public import CoreLean.NearZoneDerived
public import CoreLean.LP4y
public import CoreLean.LCM4

@[expose] public section

/-! # `prop:near-derivatives`: the trivial pair

Proof of `prop:near-derivatives`, "The function of the field": "The restriction of the trivial pair to `X` is a
representative of `𝔘^c_j(X; ½α₀, ½α₁)`: its plaquettes, its field, and its second entry vanish, and its derived
configurations, of every order and on every union of cubes in `X`, are trivial, the data being trivial."
* `zone_trivial_facts`: the trivial data of a union of cubes for its minimal sequence lie in `G`, are regular with
  every constant, and the trivial configuration is minimal for them (as `near_trivial_facts`).
* `trivial_derived_bounds`: the condition (iv) of `def:pair-space` at `(id, id)`, for every `α ⩾ 0`.
* `trivial_pairSpaceRep`: the restriction of `(id, 0)` to `X` is a representative of `𝔘^c_j(X; α₀, α₁, α₀)`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The trivial data of a union `Z` of cubes of `π_{l−1}` for its minimal sequence of the order `l`** (as
`near_trivial_facts`): they lie in `G`, are regular with every constant `ε' ≥ 0`, and the trivial
configuration is minimal for them. -/
theorem zone_trivial_facts (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L)
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    {l : ℕ} (hl1 : 1 ≤ l) (hl : l ≤ S.k) {Z : Set (Tor (ellT S.L S.mT))}
    (hZ : IsCubeUnion S (gridSide S (S.L ^ S.mM) (l - 1)) Z) :
    (∀ c, zoneV0 S Q Z l hl c ∈ G.carrier) ∧
      (∀ ε', 0 ≤ ε' → SupportedRegularData (zoneT S Q Z l hl) (SeqDom.ef (zoneT S Q Z l hl) ⁻¹' Z)
        (zoneV0 S Q Z l hl) ε') ∧
      SupportedMinimalField (zoneT S Q Z l hl) hG (SeqDom.ef (zoneT S Q Z l hl) ⁻¹' Z) Q.P.aV0
        (zoneV0 S Q Z l hl) (zoneOne S Q Z l hl) := by
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨c8, hc8, hReg⟩ := supported_regular_data_of_plaq G hGc (hS R₀) hh
  obtain ⟨cmem, hcmem, hMem⟩ := layerData_mem G hGc (hS R₀) hh
  obtain ⟨hcol, hRM, hTh, -, -, -, -, -, -, -, -, -, hOrbC⟩ :=
    zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hl1 hl hZ
  have hP₀' := hP₀
  obtain ⟨-, -, -, haV0, haV1, hB₃, -⟩ := hP₀'
  have e_aV0 : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
  have e_aV1 : Q.P.aV1 = P₀.aV1 := hSame.2.2.2.2.1
  have e_B₃ : Q.P.B₃ = P₀.B₃ := hSame.2.2.2.2.2.1
  -- the trivial configuration
  have hone : supportedConfigValue (zoneT S Q Z l hl) (SeqDom.ef (zoneT S Q Z l hl) ⁻¹' Z)
      (zoneOne S Q Z l hl) = RelativeAverage.oneC := supportedConfigValue_baseOne _ _
  have hFG : LatticeKappa.IsGField G (supportedConfigValue (zoneT S Q Z l hl)
      (SeqDom.ef (zoneT S Q Z l hl) ⁻¹' Z) (zoneOne S Q Z l hl)) := by
    rw [hone]; intro _ _; exact G.carrier.one_mem
  have hPl : ∀ i μ ν x, μ ≠ ν → PlaqIn ((zoneT S Q Z l hl).ef ⁻¹' (zoneT S Q Z l hl).Ω i ∩
      (SeqDom.ef (zoneT S Q Z l hl) ⁻¹' Z)) μ ν x →
      hs ((plaq (supportedConfigValue (zoneT S Q Z l hl) (SeqDom.ef (zoneT S Q Z l hl) ⁻¹' Z)
        (zoneOne S Q Z l hl)) μ ν x : Mat) - 1) ≤ 0 * (a0 (zoneT S Q Z l hl) /
          sp (zoneT S Q Z l hl).L (zoneT S Q Z l hl).k i) ^ 2 := fun i μ ν x _ _ => by
    rw [hone, LevelsBridge.plaq_oneC, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero, zero_mul]
  have hmem := hMem (zoneT S Q Z l hl) hTh _ hcol hRM _ hFG 0 le_rfl (by rw [mul_zero]; exact hcmem.le) hPl
  have hreg0 := hReg (zoneT S Q Z l hl) hTh _ hcol hRM _ hFG 0 le_rfl (by rw [mul_zero]; exact hc8.le) hPl
  rw [mul_zero, mul_zero] at hreg0
  have hdata : ∀ ε', 0 ≤ ε' → SupportedRegularData (zoneT S Q Z l hl)
      (SeqDom.ef (zoneT S Q Z l hl) ⁻¹' Z) (zoneV0 S Q Z l hl) ε' :=
    fun ε' hε' j μ ν x hp hw => (hreg0 j μ ν x hp hw).trans hε'
  -- the orbit of the trivial data, and the minimality of the trivial configuration
  have hOrb := hOrbC (zoneV0 S Q Z l hl) 0 le_rfl (by rw [e_aV1]; exact haV1.le) hmem (hdata 0 le_rfl)
  have hfib : zoneOne S Q Z l hl ∈ SupportedDataFibre (zoneT S Q Z l hl)
      (SeqDom.ef (zoneT S Q Z l hl) ⁻¹' Z) (zoneV0 S Q Z l hl) := fun _ _ => rfl
  have hmin := hOrb.minimum_of_critical (zoneOne S Q Z l hl) hfib
    (baseOne_regular _ hG _ (by rw [e_aV0]; exact haV0.le)) (baseOne_critical _ hG _)
  exact ⟨hmem, hdata, hmin⟩

open Classical in
/-- **The derived configurations of the trivial pair are trivial**: for every order `m ⩽ j` and every union `Z ⊂ X` of
cubes of `π_{m−1}` the hypotheses of `def:derived-minimiser` hold at `(id, id)` (`zone_derived_def`), and
`U_{m,Z}(id; id) = id^θ` on the bonds of `Z` (`zone_family_identity` for the constant family `0`, with the trivial
facts `zone_trivial_facts`), with `θ ∈ G^c`, `‖Ad_θ^{±1}‖ ⩽ 2` (`zone_W_facts`), so that its plaquettes are `id` and its
current vanishes on `Z^{∼−2}` (`gauge_bounds_tildeNeg`). -/
theorem trivial_derived_bounds (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (j : ℕ) (X : Set (Tor (ellT S.L S.mT))) (α : ℝ), 0 ≤ α →
      DerivedBounds S Q.P Q.mc Q.mc_le Q.m₁_le j X α (fun _ _ => 1) (fun _ _ => 1) := by
  classical
  obtain ⟨cF, hcF, hFam⟩ := zone_family_identity G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cD, hcD, hDef⟩ := zone_derived_def G hG hGc R₀ P₀
  obtain ⟨cW, hcW, hWf⟩ := zone_W_facts G hG hGc hconn R₀ P₀ hP₀
  intro S Q hSL hSame hϱ hM j X α hα m hm1 hmj hmk Z hZX hZ
  have hP₀' := hP₀
  obtain ⟨-, -, hR₂, -, -, -, -⟩ := hP₀'
  have e_R₂ : Q.P.R₂ = P₀.R₂ := hSame.2.2.1
  have hR₂2 : 2 ≤ Q.P.R₂ := by
    rw [e_R₂]; exact le_trans (by norm_num) (le_trans (Nat.le_add_left 6 _) hR₂)
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  obtain ⟨c₁, hc₁d⟩ : ∃ c : ℝ, c = min (min cF cD) cW / S.L := ⟨_, rfl⟩
  have hc₁ : 0 < c₁ := by rw [hc₁d]; exact div_pos (lt_min (lt_min hcF hcD) hcW) hL0
  have hLc : (S.L : ℝ) * c₁ = min (min cF cD) cW := by rw [hc₁d]; field_simp
  have kF : (S.L : ℝ) * c₁ ≤ cF := by rw [hLc]; exact (min_le_left _ _).trans (min_le_left _ _)
  have kD : (S.L : ℝ) * c₁ ≤ cD := by rw [hLc]; exact (min_le_left _ _).trans (min_le_right _ _)
  have kW : (S.L : ℝ) * c₁ ≤ cW := by rw [hLc]; exact min_le_right _ _
  have hOneG : LatticeKappa.IsGField G (fun _ _ => (1 : Matˣ) : Config N (SequenceAverages.N0 S)) :=
    fun _ _ => G.carrier.one_mem
  have hPl0 : ∀ μ ν y, μ ≠ ν → PlaqIn (fineSet S Z) μ ν y →
      hs ((plaq (fun _ _ => (1 : Matˣ) : Config N (SequenceAverages.N0 S)) μ ν y : Mat) - 1) ≤
        0 * (a0 S / sp S.L S.k m) ^ 2 := fun μ ν y _ _ => by
    rw [plaq_one, Units.val_one, sub_self, zero_mul, CoreLean.SupportCont.hs_zero]
  have hH0 : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ →
      (0 : Form1 N (SequenceAverages.N0 S)) μ x ∈ G.lieC ∧
        sp S.L S.k m * ‖(0 : Form1 N (SequenceAverages.N0 S)) μ x‖ ≤ c₁ := fun μ x _ =>
    ⟨(G.lieCSubmodule hG).zero_mem, by rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]; exact hc₁.le⟩
  have hmove0 : AverageHolo.moveC (fun _ _ => (1 : Matˣ)) (aC S • (0 : Form1 N (SequenceAverages.N0 S))) =
      fun _ _ => 1 := moveC_oneC_zero S
  -- the hypotheses of the derived minimiser
  have hDH := hDef S Q hSL hSame hR₂2 hM hϱ m hm1 hmk Z hZ (fun _ _ => 1) 0 0 c₁ le_rfl hc₁
    (by rw [mul_zero]; exact hcD.le) kD hOneG hPl0 (fun μ x hx => (hH0 μ x hx).2)
  rw [hmove0] at hDH
  have e1 : ∀ V : Config N (SequenceAverages.N0 S),
      restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z)
        (supportedConfigValue S (fineSet S Z) (restrictSupport S (fineSet S Z) V)) =
      restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) V := fun V => by
    funext b
    exact dite_eq_left b.property
  unfold DerivedHypotheses at hDH
  rw [e1] at hDH
  have hDH' : DerivedHypotheses S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z (fun _ _ => 1) (fun _ _ => 1) := hDH
  refine ⟨hDH', hDH', fun W hW => ?_⟩
  have hW1 : W = derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z (fun _ _ => 1) (fun _ _ => 1) := by
    rcases hW with h | h <;> exact h
  subst hW1
  -- the identity `U_{m,Z}(id; id) = id^θ`
  obtain ⟨hmem, hdata, hmin⟩ := zone_trivial_facts G hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM hm1 hmk hZ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hOrbZ⟩ :=
    zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hm1 hmk hZ
  have hP₀'' := hP₀
  obtain ⟨-, -, -, -, haV1, -, -⟩ := hP₀''
  have e_aV1 : Q.P.aV1 = P₀.aV1 := hSame.2.2.2.2.1
  have hOrb0 := hOrbZ _ 0 le_rfl (by rw [e_aV1]; exact haV1.le) hmem (hdata 0 le_rfl)
  rw [mul_zero] at hOrb0
  have hval : supportedConfigValue (zoneT S Q Z m hmk) (SeqDom.ef (zoneT S Q Z m hmk) ⁻¹' Z)
      (zoneOne S Q Z m hmk) = fun _ _ => 1 := by
    funext μ y
    unfold supportedConfigValue zoneOne restrictSupport
    split_ifs <;> rfl
  have eV : zoneV0 S Q Z m hmk = layerData (zoneT S Q Z m hmk) (fun _ _ => 1) := by
    show layerData _ (supportedConfigValue _ _ (zoneOne S Q Z m hmk)) = _
    rw [hval]
  rw [eV] at hmin hOrb0
  have hid := hFam S Q hSL hSame hϱ hM m hm1 hmk Z hZ (fun _ _ => 1) hOneG 0 c₁ le_rfl hc₁
    (by rw [mul_zero]; exact hcF.le) kF hPl0 S 1 one_pos (fun _ => 0) (fun _ _ _ => analyticAt_const)
    (fun _ _ _ => hH0)
    (fun _ _ _ => by
      refine ⟨fun μ x _ => G.zero_mem_lie, 0, le_rfl, by rw [mul_zero]; exact hcF.le, ?_, ?_⟩
      · erw [hmove0]; exact hmin
      · erw [hmove0]; exact hOrb0)
    0 (by rw [norm_zero]; exact one_pos) (fun _ => (G.lieCSubmodule hG).zero_mem)
  have hid' : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ →
      derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z (fun _ _ => 1) (fun _ _ => 1) μ x =
        (Config.gauge (fun _ _ => (1 : Matˣ) : Config N (SequenceAverages.N0 S))
          (blockChainTransport (derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z) (fun _ _ => 1))) μ x := fun μ x hx => by
    have h := hid μ x hx
    erw [hmove0] at h
    exact h
  -- `θ ∈ G^c`, `‖Ad_θ^{±1}‖ ⩽ 2`
  obtain ⟨hAd, hGc'⟩ := hWf S Q hSL hSame hϱ hM m hm1 hmk Z hZ (fun _ _ => 1) hOneG 0 c₁ le_rfl hc₁
    (by rw [mul_zero]; exact hcW.le) kW hPl0 0 hH0
  erw [hmove0] at hAd hGc'
  have hmM : 1 ≤ S.mM := by
    obtain ⟨-, -, hmc1, hmcM, -, -⟩ := pairSetting_geometry Q hR₂2 hM hϱ
    omega
  obtain ⟨hPW, hJW⟩ := gauge_bounds_tildeNeg hG S (n := m - 1) (by omega) hmM Z
    (derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z (fun _ _ => 1) (fun _ _ => 1)) (fun _ _ => 1)
    (blockChainTransport (derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z) (fun _ _ => 1)) hGc'
    (fun x Z' => (hAd x Z').1) hid'
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos m
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hR : 0 ≤ sp S.L S.k m / sp S.L S.k j * α := mul_nonneg (div_nonneg hsp.le hspj.le) hα
  refine ⟨fun μ ν x _ hP => ?_, fun μ x hx => ?_⟩
  · obtain ⟨-, hb⟩ := hPW μ ν x hP
    rw [plaq_one, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero, mul_zero] at hb
    exact hb.trans (mul_nonneg hR (sq_nonneg _))
  · obtain ⟨-, hb⟩ := hJW μ x hx
    have e : current (aC S) hG (fun _ _ => (1 : Matˣ) : Config N (SequenceAverages.N0 S)) μ x = 0 := by
      rw [show (fun _ _ => (1 : Matˣ) : Config N (SequenceAverages.N0 S)) = 1 from rfl, WilsonLoop.current_one]
      rfl
    rw [e, norm_zero, mul_zero] at hb
    rw [le_antisymm hb (norm_nonneg _), mul_zero]
    exact hR

open Classical in
/-- **The trivial representative**: the restriction of `(id, J(id)) = (id, 0)` to `X` is a representative of
`𝔘^c_j(X; α₀, α₁, α₀)` with the real part `id` and the form `0`, for all `α₀, α₁ ⩾ 0`. -/
theorem trivial_pairSpaceRep (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (j : ℕ) (X : Set (Tor (ellT S.L S.mT))) (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ →
      PairSpaceRep Q j X α₀ α₁ α₀
        (restrictPair S X (fun _ _ => 1) (current (aC S) hG (fun _ _ => (1 : Matˣ))))
        (restrictSupport S (fineSet S X) (fun _ _ => 1)) (fun _ => 0) := by
  classical
  intro S Q hSL hSame hϱ hM j X α₀ α₁ hα₀ hα₁
  have hJ0 : current (aC S) hG (fun _ _ => (1 : Matˣ) : Config N (SequenceAverages.N0 S)) = 0 := by
    rw [show (fun _ _ => (1 : Matˣ) : Config N (SequenceAverages.N0 S)) = 1 from rfl, WilsonLoop.current_one]
  have hone := one_value (N := N) S X
  have hf0 : formValue S X (fun _ : XBonds S X => (0 : Mat)) = 0 := by
    funext μ x
    unfold formValue
    split_ifs <;> rfl
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  refine ⟨fun b => ?_, fun b => ?_, fun _ => G.carrier.one_mem, fun μ ν x _ _ => ?_, fun B _ => ?_,
    fun _ => (G.lieCSubmodule hG).zero_mem, ?_, ?_, fun μ ν x _ _ => ?_, ?_, ?_⟩
  · show current (aC S) hG (fun _ _ => (1 : Matˣ)) b.val.1 b.val.2 ∈ G.lieC
    rw [hJ0]; exact (G.lieCSubmodule hG).zero_mem
  · show (1 : Matˣ) = expU ((Complex.I * aC S) • (0 : Mat)) * 1
    rw [smul_zero, mul_one]
    exact (expU_zero).symm
  · rw [hone]; exact plaq_one_le S μ ν x hα₀ j
  · rw [hone]
    refine boxGauge_one S j B ?_
    have := gridSide_pos S S.mM j
    have hBr : 0 ≤ Q.Br := zero_le_one.trans Q.one_le_Br
    unfold boxSide
    positivity
  · rw [hf0]
    have : sup1On S X (0 : Form1 N (SequenceAverages.N0 S)) ≤ 0 := (supOn_le_iff le_rfl).2 fun _ _ => by simp
    nlinarith only [this, hsp, hα₁]
  · rw [hf0]
    have : supGradOn S X (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) (fun _ _ => 1)))
        (0 : Form1 N (SequenceAverages.N0 S)) ≤ 0 :=
      (supOn_le_iff le_rfl).2 fun q _ => by
        simp [Transports.gradU, Dfw, Ad]
    nlinarith only [this, hsp, hα₁]
  · have hpc : pairConfig S (restrictPair S X (fun _ _ => (1 : Matˣ))
        (current (aC S) hG (fun _ _ => (1 : Matˣ)))) = fun _ _ => 1 := one_value S X
    rw [hpc]; exact plaq_one_le S μ ν x hα₀ j
  · have h := second_size_of_bound S hG Q.βd X (supportedConfigValue S (fineSet S X)
      (restrictSupport S (fineSet S X) (fun _ _ => 1))) (current (aC S) hG (fun _ _ => (1 : Matˣ))) (j := j) hα₀
      (fun μ x => by rw [hJ0]; exact (G.lieCSubmodule hG).zero_mem)
      (fun μ x _ => by rw [hJ0, Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]; exact hα₀)
    exact h
  · have hD := trivial_derived_bounds G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM j X α₀ hα₀
    have hpc : pairConfig S (restrictPair S X (fun _ _ => (1 : Matˣ))
        (current (aC S) hG (fun _ _ => (1 : Matˣ)))) = fun _ _ => 1 := one_value S X
    rw [hpc, hone]
    exact hD

end RetainedSmallField
end CoreLean

end
