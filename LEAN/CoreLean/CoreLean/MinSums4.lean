module

public import CoreLean.LR4
public import CoreLean.LCM5
public import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes

@[expose] public section

/-! # `lem:minimal-sums`, MS4: the pure gauges in the spaces

BALABAN_CORE.tex, proof of `lem:minimal-sums`(i): "the pairs of `U_j(e^{iB}) = (e^{ia₀𝓗_j(B)})^{w_B}` are the transforms
of the pairs `𝔭_X(B)` by `w_B`, with values in `G` […]; they lie in the spaces". The pairs of a transform `U^w` are reached
here without the invariance of the spaces (whose condition (iv) needs the covariance of the derived configurations): the
pair of `(e^{ia₀𝓗})^w = e^{ia₀Ad_w𝓗}·id^w` is the moved pair, over the pure gauge `id^w`, of the field `Ad_w𝓗`, and
`prop:space-stability`(ii) applies at the base `id^w` (MS5). This file puts the base in the spaces.

* `derived_bounds_full`: the condition (iv) of `def:pair-space` for a configuration which is critical and regular for the
  sequences `𝖲_m` (`Ω₁ = ⋯ = Ω_m = 𝕋`, `fullSeq S m`) for `m ≤ j`, on every set `X`. The proof is that of
  `derived_bounds_critical` (LCM5), whose only use of the sequence `S` and of `X ⊂ Ω_j` is the nesting of the domains of
  the minimal sequences of the unions `Z ⊂ X` in those of `S` (`critical_derived_self`); the sequence `𝖲_m`, whose domains
  up to `m` are the torus, contains them for every `Z`.
* `pureGauge`: the pure gauge `id^w`. `pureGauge_facts`: it lies in `G`, its plaquettes are `id` and its current `0`;
  `pureGauge_regular`, `pureGauge_critical`: it is regular and critical for every sequence.
* `pureGauge_rep`: the restriction of `(id^w, J(id^w)) = (id^w, 0)` to any set `X` is a representative of
  `𝔘^c_j(X; α₀, α₁, α₀)` with the real part `id^w` and `A' = 0`, for `α₀` below a number of `G` and `L` (the smallness
  conditions of `lem:critical-membership`): (i) its plaquettes are `id`, the gauge of a box is `v = w^{-1}` with `A = 0`;
  (ii) `A' = 0`; (iii) its current vanishes; (iv) `derived_bounds_full`.
* `derived_bounds_full`, `pureGauge`, `pureGauge_facts`, `pureGauge_regular`, `pureGauge_critical`, `pureGauge_rep`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- **The condition (iv) of `def:pair-space` at a configuration critical for the sequences `𝖲_m`** (see the module
documentation). -/
theorem derived_bounds_full {G : GaugeGroup N} {hG : G.LieInput} (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hComplex : G.carrier ≤ G.complexified) (S : SeqDom)
    (Q : PairSetting hG S) (hP : Q.P.Good) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hRMS : 2 * S.L ≤ S.R * S.L ^ S.mM) {cL cmem cSmall : ℝ}
    (hLCM1 : ∀ (T : SeqDom), hS T = hS S → ∀ (W : Set (Site (SequenceAverages.N0 T))), SupportCollar T W →
      2 * T.L ≤ T.R * T.L ^ T.mM → ∀ (U : Config N (SequenceAverages.N0 T)), LatticeKappa.IsGField G U →
      ∀ α₀ : ℝ, 0 ≤ α₀ → α₀ ≤ cL → ∀ j : ℕ, (∀ i, j < i → T.Ω i = ∅) →
      (∀ μ ν x, μ ≠ ν → PlaqIn W μ ν x → hs ((plaq U μ ν x : Mat) - 1) ≤ α₀ * (a0 T / sp T.L T.k j) ^ 2) →
      SupportedRegularData T W (layerData T U) (2 * α₀))
    (hMem : ∀ (T : SeqDom), hS T = hS S → ∀ (W : Set (Site (SequenceAverages.N0 T))), SupportCollar T W →
      2 * T.L ≤ T.R * T.L ^ T.mM → ∀ (U : Config N (SequenceAverages.N0 T)), LatticeKappa.IsGField G U →
      ∀ α₀ : ℝ, 0 ≤ α₀ → (T.L : ℝ) ^ 2 * α₀ ≤ cmem →
      (∀ i μ ν x, μ ≠ ν → PlaqIn (T.ef ⁻¹' T.Ω i ∩ W) μ ν x →
        hs ((plaq U μ ν x : Mat) - 1) ≤ α₀ * (a0 T / sp T.L T.k i) ^ 2) →
      ∀ cb : LBond T, layerData T U cb ∈ G.carrier)
    (hChart : ∀ (Q' : SeqDom), hS Q' = hS S → ∀ (P : DerivedConstants hG Q'.L) (hm : P.m₁ ≤ Q'.mM)
      (Y : Set (Tor (ellT Q'.L Q'.mT))),
      Q'.L * P.R₂ * Q'.L ^ P.m₁ ≤ Q'.L ^ Q'.mM → 27 ≤ Q'.R → P.ϱ ≤ ((Q'.R * Q'.L ^ Q'.mM : ℕ) : ℝ) →
      10 * Q'.L ^ Q'.mM < Q'.L ^ Q'.mT → RetainedSupportWideCollar Q' P.m₁ P.R₂ Y →
      let T₁ := retainedBaseReblock Q' P.m₁ hm (retained_base_cells hm)
      let Yf₁ := SeqDom.ef T₁ ⁻¹' Y
      SupportCollar T₁ Yf₁ → 2 * T₁.L ≤ T₁.R * T₁.L ^ T₁.mM →
      ∀ (U V : SupportedConfig T₁ Yf₁ N) {ε₁ : ℝ}, 0 ≤ ε₁ → P.C_d' * ε₁ ≤ P.aV1' →
        (T₁.L : ℝ) ^ 2 * (P.B₃ * ε₁) ≤ cSmall → 0 ≤ P.B₃ →
        (∀ c, supportData hG Q' P hm Y U c ∈ G.carrier) →
        SupportedRegularData T₁ Yf₁ (supportData hG Q' P hm Y U) ε₁ →
        SupportDeviationDefined hG Q' P hm Y U V → ‖supportDeviation hG Q' P hm Y U V‖ < P.C_d * ε₁ →
        RetainedSupportedMinimalOrbitAt hG T₁ Yf₁ (supportData hG Q' P hm Y U) P.aV0 (P.B₃ * ε₁) →
        ∃ d : SupportChart hG Q' P hm Y U V, d.ε₁ = ε₁)
    (U : Config N (SequenceAverages.N0 S)) (hUG : LatticeKappa.IsGField G U)
    {j : ℕ} (hjk : j ≤ S.k) (X : Set (Tor (ellT S.L S.mT)))
    (hRegO : ∀ m (hmk : m ≤ S.k), m ≤ j → RegularField (fullSeq S m hmk) hG U Q.P.aV0)
    (hCritO : ∀ m (hmk : m ≤ S.k), m ≤ j → CriticalField (fullSeq S m hmk) hG U)
    {α₀ : ℝ} (hα₀ : 0 < α₀) (hαL : α₀ ≤ cL) (hαm : (S.L : ℝ) ^ 2 * α₀ ≤ cmem)
    (hαs : (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * α₀)) ≤ cSmall)
    (hadm : Q.P.C_d' * (2 * α₀) ≤ Q.P.aV1') (haV1 : 2 * α₀ ≤ Q.P.aV1)
    (hPl : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
      hs ((plaq U μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k j) ^ 2)
    (hJ : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → sp S.L S.k j ^ 3 * ‖current (aC S) hG U μ x‖ ≤ α₀) :
    DerivedBounds S Q.P Q.mc Q.mc_le Q.m₁_le j X α₀ U U := by
  classical
  intro m hm1 hmj hmk Z hZX hZ
  have hP' := hP
  obtain ⟨-, hR₁, hR₂, haV0, -, hB₃, hOrb⟩ := hP'
  have hR₂2 : 2 ≤ Q.P.R₂ := (by norm_num : 2 ≤ 6).trans ((Nat.le_add_left 6 _).trans hR₂)
  obtain ⟨hMesh, hϱ27, hmc1, hmcM, hTor, hR₂27⟩ := pairSetting_geometry Q hR₂2 hM hϱ
  obtain ⟨hcol, hRM, hΩe, hWide⟩ := minimal_seq_facts S Q hR₂2 hM hϱ hm1 hmk hZ
  have hLpos : 0 < S.L := S.Lpos
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspm := Lattices.sp_pos (k := S.k) S.Lpos m
  have hmono : ∀ i, i ≤ j → (a0 S / sp S.L S.k j) ^ 2 ≤ (a0 S / sp S.L S.k i) ^ 2 := by
    intro i hi
    have h1 : sp S.L S.k i ≤ sp S.L S.k j := by
      unfold sp; gcongr
      all_goals first | exact (eta_pos S.Lpos).le | exact_mod_cast S.Lpos
    have h0 : 0 ≤ a0 S / sp S.L S.k j := div_nonneg (a0_pos S).le hspj.le
    have h2 : a0 S / sp S.L S.k j ≤ a0 S / sp S.L S.k i :=
      div_le_div_of_nonneg_left (a0_pos S).le (Lattices.sp_pos S.Lpos i) h1
    exact pow_le_pow_left₀ h0 h2 2
  -- the restriction of `U` to `Z`
  have hVG : LatticeKappa.IsGField G (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
      (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z)
      (restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) U)) :=
    supportedConfigValue_isGField _ G _ _ (fun b => hUG b.val.1 b.val.2)
  have hplaqZ : ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) μ ν x →
      hs ((plaq (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z)
        (restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) U)) μ ν x : Mat) - 1) ≤
        α₀ * (a0 S / sp S.L S.k j) ^ 2 := by
    intro μ ν x hne hP
    rw [plaq_restrict_eq (S := derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) (X := Z) U hP]
    exact hPl μ ν x hne ⟨hZX hP.1, hZX hP.2.1, hZX hP.2.2.1, hZX hP.2.2.2⟩
  have hdmem := hMem (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) rfl _ hcol hRM _ hVG α₀ hα₀.le hαm (fun i μ ν x hne hP => by
    have hi : i ≤ m := by
      by_contra hc
      have e := hΩe i (by omega)
      have := hP.1.1
      change _ ∈ (derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z).Ω i at this
      rw [e] at this
      exact this
    exact (hplaqZ μ ν x hne ⟨hP.1.2, hP.2.1.2, hP.2.2.1.2, hP.2.2.2.2⟩).trans
      (mul_le_mul_of_nonneg_left (hmono i (hi.trans hmj)) hα₀.le))
  have hdreg := hLCM1 (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) rfl _ hcol hRM _ hVG α₀ hα₀.le hαL m hΩe (fun μ ν x hne hP =>
    (hplaqZ μ ν x hne hP).trans (mul_le_mul_of_nonneg_left (hmono m hmj) hα₀.le))
  -- the deviation of `U` from itself
  have hdef : DeviationDefined S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z
      (restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) U)
      (restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) U) := by
    intro c _
    have e : deviationMatrix S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z
        (restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) U)
        (restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) U) c = 1 := by
      simp only [deviationMatrix, derivedData]
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [e]
    exact spectrum_one_slitPlane
  have hdev0 : derivedDeviation S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z
      (restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) U)
      (restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) U) = 0 :=
    supportDeviation_self _
  have hCd := Q.P.one_le_C_d
  have hsmall : ‖derivedDeviation S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z
      (restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) U)
      (restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) U)‖ < Q.P.C_d * (2 * α₀) := by
    rw [hdev0, norm_zero]; positivity
  have hHyp : DerivedHypotheses S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z U U :=
    ⟨2 * α₀, by positivity, hadm, hdmem, hdreg, hdef, hsmall⟩
  refine ⟨hHyp, hHyp, ?_⟩
  -- the derived configuration
  have hRT : Q.P.R₂ ≤ (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).R := hR₂27
  have hTor' : 10 * (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).L ^
      (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).mM <
      (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).L ^
        (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).mT := by
    show 10 * S.L ^ Q.P.m₁ < S.L ^ S.mT
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right hLpos (Q.m₁_le.trans le_rfl))) (lt_of_le_of_lt
      (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right hLpos le_rfl)) hTor)
  have hOrbV := hOrb (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) rfl rfl hRT hTor' Z hWide
    (supportData hG (derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z) Q.P Q.m₁_le Z
      (restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) U))
    (2 * α₀) (by positivity) haV1 hdmem hdreg
  have hne := derived_chart_exists (Q := derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z) (P := Q.P) (hm := Q.m₁_le) rfl hP hChart hMesh le_rfl hϱ27 hTor hWide _ _ (by positivity)
    hadm haV1 hαs hdmem hdreg hdef hsmall
  have hD : Nonempty (DerivedChart S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z
      (restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) U)
      (restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) U)) :=
    ⟨(Classical.choice hne).toDerived⟩
  have hNest : ∀ j' (x : Site (SequenceAverages.N0 (fullSeq S m hmk))),
      (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).ef
        (retained_comparison_lattice_size (fullSeq S m hmk) (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
          rfl rfl rfl ▸ x) ∈ (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).Ω j' →
        (fullSeq S m hmk).ef x ∈ (fullSeq S m hmk).Ω j' := by
    intro j' x hx
    by_cases hj'm : j' ≤ m
    · show _ ∈ (if j' ≤ m then univ else ∅)
      rw [ite_eq_left_iff.mpr (fun h => absurd hj'm h)]; trivial
    · change S.ef x ∈ (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).Ω j' at hx
      have e := hΩe j' (by omega)
      rw [show (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).Ω j' = ∅ from e] at hx
      exact hx.elim
  obtain ⟨u, hu, -, hrel⟩ := critical_derived_self (Q := derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z) (P := Q.P)
    (hm := Q.m₁_le) (Y := Z) (S := fullSeq S m hmk) hGc hconn hRMS rfl rfl rfl hNest hcol hRM Set.univ (fun _ _ _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _) U
    (hRegO m hmk hmj).1 (regularField_baseBounds (fullSeq S m hmk) U haV0.le (hRegO m hmk hmj)) (hCritO m hmk hmj)
    hOrbV (Classical.choice hD).toSupport
  have hWeq : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ →
      derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z U U μ x = (U.gauge u) μ x := by
    intro μ x hx
    have e1 : derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z U U =
        (Classical.choice hD).toSupport.moved (supportDeviation hG (derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z) Q.P
          Q.m₁_le Z
          (restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
            (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) U)
          (restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
            (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) U)) := by
      show derivedMinimiserOn _ _ _ _ _ _ _ _ _ _ _ = _
      rw [derivedMinimiserOn, dite_eq_left hD, DerivedChart.config_eq]
    have h2 := congrFun hrel ⟨(μ, x), hx⟩
    rw [e1]
    simp only [restrictSupport, gaugeSupportedConfig, Config.gauge] at h2
    rw [support_config_value_on (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
      (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) U μ x hx] at h2
    exact h2
  obtain ⟨hPlW, hJW⟩ := gauge_eq_tildeNeg_G hG hComplex S (n := m - 1) (by omega) (by omega) Z _ U u hu hWeq
  intro W hW
  have hWW : W = derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z U U := by rcases hW with h | h <;> exact h
  subst hWW
  have hratio : sp S.L S.k m ≤ sp S.L S.k j := by
    unfold sp; gcongr
    all_goals first | exact (eta_pos S.Lpos).le | exact_mod_cast S.Lpos
  have hr0 : 0 ≤ sp S.L S.k m / sp S.L S.k j := div_nonneg hspm.le hspj.le
  have hr1 : sp S.L S.k m / sp S.L S.k j ≤ 1 := (div_le_one hspj).2 hratio
  refine ⟨fun μ ν x hne hP => ?_, fun μ x hx => ?_⟩
  · obtain ⟨hPZ, heq⟩ := hPlW μ ν x hP
    rw [heq]
    refine (hPl μ ν x hne ⟨hZX hPZ.1, hZX hPZ.2.1, hZX hPZ.2.2.1, hZX hPZ.2.2.2⟩).trans ?_
    have e : α₀ * (a0 S / sp S.L S.k j) ^ 2 =
        (sp S.L S.k m / sp S.L S.k j) ^ 2 * α₀ * (a0 S / sp S.L S.k m) ^ 2 := by
      field_simp
    rw [e]
    have h0 : 0 ≤ α₀ * (a0 S / sp S.L S.k m) ^ 2 := by positivity
    have h1 : (sp S.L S.k m / sp S.L S.k j) ^ 2 ≤ sp S.L S.k m / sp S.L S.k j := by
      rw [sq]; exact mul_le_of_le_one_left hr0 hr1
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 h0
  · obtain ⟨hxZ, heq⟩ := hJW μ x hx
    rw [heq]
    have hb := hJ μ x ⟨hZX hxZ.1, hZX hxZ.2⟩
    have e : sp S.L S.k m ^ 3 * ‖current (aC S) hG U μ x‖ =
        (sp S.L S.k m / sp S.L S.k j) ^ 3 * (sp S.L S.k j ^ 3 * ‖current (aC S) hG U μ x‖) := by
      field_simp
    rw [e]
    have h3 : (sp S.L S.k m / sp S.L S.k j) ^ 3 ≤ sp S.L S.k m / sp S.L S.k j := by
      have : (sp S.L S.k m / sp S.L S.k j) ^ 3 ≤ (sp S.L S.k m / sp S.L S.k j) ^ 1 :=
        pow_le_pow_of_le_one hr0 hr1 (by norm_num)
      simpa using this
    have h0 : 0 ≤ sp S.L S.k j ^ 3 * ‖current (aC S) hG U μ x‖ := by positivity
    calc (sp S.L S.k m / sp S.L S.k j) ^ 3 * (sp S.L S.k j ^ 3 * ‖current (aC S) hG U μ x‖)
        ≤ (sp S.L S.k m / sp S.L S.k j) ^ 3 * α₀ := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ sp S.L S.k m / sp S.L S.k j * α₀ := mul_le_mul_of_nonneg_right h3 hα₀.le


/-! ### The pure gauges -/

/-- **The pure gauge `id^w`.** -/
def pureGauge {n : ℕ} (w : Site n → GLN) : Config N n := Config.gauge (fun _ _ => (1 : GLN)) w

/-- `id^w` lies in `G` for `w` with values in `G`; its plaquettes are `id`; its current vanishes (`eq:current-covariance`
and `J(id) = 0`). -/
theorem pureGauge_facts {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] (a : ℂ) {w : Site n → GLN}
    (hw : ∀ x, w x ∈ G.carrier) :
    LatticeKappa.IsGField G (pureGauge w) ∧ (∀ μ ν x, plaq (pureGauge w) μ ν x = 1) ∧
      current a hG (pureGauge w) = 0 := by
  refine ⟨fun μ x => ?_, fun μ ν x => ?_, ?_⟩
  · show w x * 1 * (w (x + unit n μ))⁻¹ ∈ G.carrier
    exact G.carrier.mul_mem (G.carrier.mul_mem (hw x) G.carrier.one_mem) (G.carrier.inv_mem (hw _))
  · unfold pureGauge
    rw [plaq_gauge, show (fun _ _ => (1 : GLN) : Config N n) = 1 from rfl, WilsonLoop.plaq_one, mul_one,
      mul_inv_cancel]
  · unfold pureGauge
    rw [current_gauge_of_mem_carrier a hG _ hw, show (fun _ _ => (1 : GLN) : Config N n) = 1 from rfl,
      WilsonLoop.current_one]
    funext μ x
    simp [AdF1, Ad]

/-- **`id^w` is regular for every sequence**, with every constant `α ≥ 0`. -/
theorem pureGauge_regular {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom) {w : Site (SequenceAverages.N0 T) → GLN}
    (hw : ∀ x, w x ∈ G.carrier) {α : ℝ} (hα : 0 ≤ α) : RegularField T hG (pureGauge w) α := by
  obtain ⟨hGw, hP, hJ⟩ := pureGauge_facts hG (aC T) hw
  refine ⟨hGw, fun i _ => ⟨fun μ ν x _ _ => ?_, fun μ x _ _ => ?_⟩⟩
  · rw [hP, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
    have := Lattices.sp_pos (k := T.k) T.Lpos i
    positivity
  · rw [hJ, Pi.zero_apply, Pi.zero_apply, norm_zero]
    have := Lattices.sp_pos (k := T.k) T.Lpos i
    positivity

/-- **`id^w` is critical for every sequence**: its current vanishes. -/
theorem pureGauge_critical {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom) {w : Site (SequenceAverages.N0 T) → GLN}
    (hw : ∀ x, w x ∈ G.carrier) : CriticalField T hG (pureGauge w) := by
  intro A _ _
  rw [(pureGauge_facts hG (aC T) hw).2.2]
  exact map_zero _

/-- **The pure gauge in the spaces** (see the module documentation): the restriction of `(id^w, J(id^w))` to `X` is a
representative of `𝔘^c_j(X; α₀, α₁, α₀)` with the real part `id^w` and `A' = 0`. -/
theorem pureGauge_rep (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ (Q : PairSetting hG S), Q.P.Good →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.ϱ ≤ Q.layer.ϱb → 2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (w : Site (SequenceAverages.N0 S) → GLN), (∀ x, w x ∈ G.carrier) →
    ∀ (j : ℕ), j ≤ S.k → ∀ (X : Set (Tor (ellT S.L S.mT))),
    ∀ α₀ : ℝ, 0 < α₀ → α₀ ≤ c → (S.L : ℝ) ^ 2 * α₀ ≤ c → (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * α₀)) ≤ c →
      Q.P.C_d' * (2 * α₀) ≤ Q.P.aV1' → 2 * α₀ ≤ Q.P.aV1 →
    ∀ α₁ : ℝ, 0 < α₁ → PairSpaceRep Q j X α₀ α₁ α₀
      (restrictPair S X (pureGauge w) (current (aC S) hG (pureGauge w)))
      (restrictSupport S (fineSet S X) (pureGauge w)) 0 := by
  classical
  obtain ⟨cL, hcL, hLCM1⟩ := supported_regular_data_of_uniform_plaq G hGc h hh
  obtain ⟨cmem, hcmem, hMem⟩ := layerData_mem G hGc h hh
  obtain ⟨cSmall, hcSmall, hChart⟩ := supportChart_exists_eps G hG hGc hconn h hh
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨min (min cL cmem) cSmall, lt_min (lt_min hcL hcmem) hcSmall, ?_⟩
  intro S hSh Q hP hM hϱ hRMS w hw j hjk X α₀ hα₀ hαc hαLc hαBc hadm haV1 α₁ hα₁
  have hαL : α₀ ≤ cL := hαc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hαm : (S.L : ℝ) ^ 2 * α₀ ≤ cmem := hαLc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hαs : (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * α₀)) ≤ cSmall := hαBc.trans (min_le_right _ _)
  have hLCM1' := fun T (hT : hS T = hS S) => hLCM1 T (hT.trans hSh)
  have hMem' := fun T (hT : hS T = hS S) => hMem T (hT.trans hSh)
  have hChart' := fun Q' (hT : hS Q' = hS S) => hChart Q' (hT.trans hSh)
  have hP' := hP
  obtain ⟨-, -, -, haV0, -⟩ := hP'
  obtain ⟨hUG, hPlq, hJ0⟩ := pureGauge_facts hG (aC S) hw
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hPl : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
      hs ((plaq (pureGauge w) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k j) ^ 2 := fun μ ν x _ _ => by
    rw [hPlq, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
    positivity
  have hJ : ∀ μ x, x ∈ bondsOf (fineSet S X) μ →
      sp S.L S.k j ^ 3 * ‖current (aC S) hG (pureGauge w) μ x‖ ≤ α₀ := fun μ x _ => by
    rw [hJ0, Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]; exact hα₀.le
  have hJl : ∀ μ x, current (aC S) hG (pureGauge w) μ x ∈ G.lieC := fun μ x => by
    rw [hJ0]; exact (G.lieCSubmodule hG).zero_mem
  have hz : formValue S X (0 : XBonds S X → Mat) = 0 := by
    funext i x; simp [formValue]
  have hD := derived_bounds_full hGc hconn hComplex S Q hP hM hϱ hRMS hLCM1' hMem' hChart' (pureGauge w) hUG hjk X
    (fun m hmk _ => pureGauge_regular hG (fullSeq S m hmk) hw haV0.le)
    (fun m hmk _ => pureGauge_critical hG (fullSeq S m hmk) hw) hα₀ hαL hαm hαs hadm haV1 hPl hJ
  refine
    { second_mem := fun b => hJl b.val.1 b.val.2
      rep := fun b => by simp [restrictPair]
      real_mem := fun b => hUG b.val.1 b.val.2
      real_plaq := fun μ ν x hne hPq => by
        rw [plaq_restrict_eq (S := S) (X := X) (pureGauge w) hPq]; exact hPl μ ν x hne hPq
      real_boxes := fun B hB => ?_
      form_mem := fun _ => (G.lieCSubmodule hG).zero_mem
      form_sup := ?_
      form_grad := ?_
      plaq_bound := fun μ ν x hne hPq => by
        show hs ((plaq (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) (pureGauge w)))
          μ ν x : Mat) - 1) ≤ _
        rw [plaq_restrict_eq (S := S) (X := X) (pureGauge w) hPq]; exact hPl μ ν x hne hPq
      second_size := second_size_of_bound S hG Q.βd X _ (current (aC S) hG (pureGauge w)) hα₀.le hJl hJ
      derived := DerivedBounds.anti_congr subset_rfl
        (fun μ x hx => (support_config_value_on S _ (pureGauge w) μ x hx).symm)
        (fun μ x hx => (support_config_value_on S _ (pureGauge w) μ x hx).symm) hD }
  · -- the gauge of a box: `v = w⁻¹`, `A = 0`
    have hK : 0 ≤ boxSide S j B / sp S.L S.k j * Q.Br * α₀ := by
      have := gridSide_pos S S.mM j
      have hBr : 0 ≤ Q.Br := zero_le_one.trans Q.one_le_Br
      unfold boxSide
      positivity
    refine ⟨fun x => (w (reduceCover (SequenceAverages.N0 S) x))⁻¹, fun _ _ => 0,
      fun x _ => G.carrier.inv_mem (hw _), fun μ x hx hx' => ?_, fun μ x _ _ => ?_, fun μ ν x _ _ _ _ => ?_⟩
    · rw [support_config_value_on S _ (pureGauge w) μ _ (box_bond_mem S hB hx hx')]
      show (w (reduceCover (SequenceAverages.N0 S) x))⁻¹ *
          (w (reduceCover (SequenceAverages.N0 S) x) * 1 *
            (w (reduceCover (SequenceAverages.N0 S) x + unit (SequenceAverages.N0 S) μ))⁻¹) *
          ((w (reduceCover (SequenceAverages.N0 S) (x + coverUnit μ)))⁻¹)⁻¹ =
        expU (Complex.I • ((a0 S : ℂ) • (0 : Mat)))
      rw [reduceCover_add, reduceCover_unit, smul_zero, smul_zero, expU_zero]
      group
    · simpa using hK
    · simpa using hK
  · rw [hz]
    have : sup1On S X (0 : Form1 N (SequenceAverages.N0 S)) ≤ 0 :=
      (supOn_le_iff le_rfl).2 fun _ _ => by simp
    refine (mul_le_mul_of_nonneg_left this hspj.le).trans ?_
    rw [mul_zero]; exact hα₁.le
  · rw [hz]
    have : supGradOn S X (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) (pureGauge w)))
        (0 : Form1 N (SequenceAverages.N0 S)) ≤ 0 :=
      (supOn_le_iff le_rfl).2 fun _ _ => by simp [Transports.gradU, Dfw, Ad]
    refine (mul_le_mul_of_nonneg_left this (sq_nonneg _)).trans ?_
    rw [mul_zero]; exact hα₁.le

end RetainedSmallField
end CoreLean

end
