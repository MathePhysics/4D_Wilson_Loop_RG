module

public import CoreLean.LCM5
public import CoreLean.RegularOn

@[expose] public section

/-! # `lem:critical-membership`, LCM6: the statement

`lem:critical-membership`: for a critical gauge field `U` in `𝔘(a^v_0)` of the sequence, `j ≤ k`, `X ⊂ Ω_j`, and
`α₀` such that `2α₀` is a constant `ε₁` of `thm:background-field` on the supports `Z ⊂ X`, if `U` satisfies the
condition (i) of `def:pair-space` on `X` and `a_j³‖J(U)(b)‖ ≤ α₀` for the bonds `b` of `X`, then
* for `1 ≤ m ≤ j` and every union `Z ⊂ X` of cubes of a grid `π^{M_c}_{j'}` (`j' ≥ 1`; among them the unions of cubes
  of `π^{M_c}_m`, of `π_{m−1}`, and `X` itself if `X ∈ 𝐃_j`), `U_{m,Z}(U; U)` is, on the bonds of `Z`, the transform
  of `U` by a gauge transformation with values in `G` which is trivial on the determining set of the minimal sequence
  of `Z` (`critical_derived_gauge`, the proof of LCM5 with the grid `π^{M_c}_{j'}` in place of `π_{m−1}`);
* `(U|_X, J(U)|_X) ∈ 𝔘^c_j(X; α₀, α₁, α₀)` for every `α₁ > 0`, with the representative `A' = 0`: (i) is assumed,
  (ii) holds because `A' = 0`, (iii) by the plaquettes of (i) and LCM4, (iv) by LCM5.
The smallness conditions on `α₀` are those of LCM1 (`α₀ ≤ c`), of `layerData_mem` (`L²α₀ ≤ c`), and of
`supportChart_exists_eps` (`L²B₃·2α₀ ≤ c`), with one constant `c` depending on `h = (L − 1)/2`, and the admissibility
`C_d'·2α₀ ≤ a'^v_1`, `2α₀ ≤ a^v_1` of `ε₁ = 2α₀`.
* `critical_derived_gauge`, `critical_membership`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- **`lem:critical-membership`, the first assertion** (see the module documentation). -/
theorem critical_derived_gauge {G : GaugeGroup N} {hG : G.LieInput} (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (S : SeqDom)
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
    {W : Set (Site (SequenceAverages.N0 S))} (hcolW : SupportCollar S W)
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ μ x, U μ x ∈ G.carrier)
    (hReg : RetainedBaseFieldBounds (S := S) hG W U Q.P.aV0) (hCrit : CriticalField S hG U)
    {j : ℕ} (hjk : j ≤ S.k) (X : Set (Tor (ellT S.L S.mT))) (hXj : X ⊆ S.Ω j) (hXW : fineSet S X ⊆ W)
    {α₀ : ℝ} (hα₀ : 0 < α₀) (hαL : α₀ ≤ cL) (hαm : (S.L : ℝ) ^ 2 * α₀ ≤ cmem)
    (hαs : (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * α₀)) ≤ cSmall)
    (hadm : Q.P.C_d' * (2 * α₀) ≤ Q.P.aV1') (haV1 : 2 * α₀ ≤ Q.P.aV1)
    (hPl : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
      hs ((plaq U μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k j) ^ 2)
    {m : ℕ} (hm1 : 1 ≤ m) (hmj : m ≤ j) (hmk : m ≤ S.k) (Z : Set (Tor (ellT S.L S.mT))) (hZX : Z ⊆ X)
    {j' : ℕ} (hj' : 1 ≤ j') (hj'k : Q.mc + j' ≤ S.mT + S.k) (hZ : IsCubeUnion S (gridSide S (S.L ^ Q.mc) j') Z) :
    DerivedHypotheses S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z U U ∧
    ∃ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.carrier) ∧
      FixesDetermining (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) u ∧
      ∀ μ x, x ∈ bondsOf (fineSet S Z) μ →
        derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z U U μ x = (U.gauge u) μ x := by
  classical
  have hP' := hP
  obtain ⟨-, hR₁, hR₂, haV0, -, hB₃, hOrb⟩ := hP'
  have hR₂2 : 2 ≤ Q.P.R₂ := by have := S.three_le_L; nlinarith
  obtain ⟨hMesh, hϱ27, hmc1, hmcM, hTor, hR₂27⟩ := pairSetting_geometry Q hR₂2 hM hϱ
  have hWide := minimal_support_collar S (m₁ := Q.P.m₁) hj' hj'k hmk Q.mc_le hZ hMesh
  have hcol : SupportCollar (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
      (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) :=
    WalkFamilies.supportCollar_of_wide _ Q.m₁_le _ hWide hR₂2
  have hRM : 2 * (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).L ≤
      (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).R *
        (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).L ^
          (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).mM :=
    WalkFamilies.reblock_two_L_le _ Q.m₁_le _ (by change 2 ≤ 27; norm_num) hmc1
  have hΩe : ∀ i, m < i → (derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z).Ω i = ∅ :=
    fun i hi => minimalSeq_Ω_of_lt hmk Q.mc_le hi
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
    nlinarith
  -- the restriction of `U` to `Z`
  have hVG : LatticeKappa.IsGField G (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
      (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z)
      (restrictSupport (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) U)) :=
    supportedConfigValue_isGField _ G _ _ (fun b => hU b.val.1 b.val.2)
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
  refine ⟨hHyp, ?_⟩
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
  have hNest : ∀ j' (x : Site (SequenceAverages.N0 S)),
      (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).ef
        (retained_comparison_lattice_size S (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) rfl rfl rfl ▸ x) ∈
        (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).Ω j' → S.ef x ∈ S.Ω j' := by
    intro j' x hx
    change S.ef x ∈ (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).Ω j' at hx
    rcases Nat.eq_zero_or_pos j' with rfl | hj'
    · rw [S.Ω_zero]; trivial
    · by_cases hj'm : j' ≤ m
      · have e : (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).Ω j' =
            minimalDomain S Q.P.m₁ Q.mc Z j' := minimalSeq_Ω hmk Q.mc_le hj'm
        rw [e] at hx
        exact S.Ω_anti (hj'm.trans hmj) (hXj (hZX (CoreLean.RetainedSmallField.minimalDomain_subset_X S Q.P.m₁ Q.mc Z j' hj' hx)))
      · have e := hΩe j' (by omega)
        rw [show (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).Ω j' = ∅ from e] at hx
        exact hx.elim
  obtain ⟨u, hu, hfix, hrel⟩ := critical_derived_self (Q := derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z) (P := Q.P)
    (hm := Q.m₁_le) (Y := Z) hGc hconn hRMS rfl rfl rfl hNest hcol hRM W hcolW
    (fun x hx => hXW (hZX hx)) U hU hReg hCrit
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
  exact ⟨u, hu, hfix, hWeq⟩

/-- **`lem:critical-membership`, with the representative** `(U|_X, A' = 0)` (see the module documentation). -/
theorem critical_membership_rep (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ (Q : PairSetting hG S), Q.P.Good →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.ϱ ≤ Q.layer.ϱb → 2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ {W : Set (Site (SequenceAverages.N0 S))}, SupportCollar S W →
    ∀ (U : Config N (SequenceAverages.N0 S)), RegularOn S hG W U Q.P.aV0 → CriticalField S hG U →
    ∀ (j : ℕ), j ≤ S.k → ∀ (X : Set (Tor (ellT S.L S.mT))), X ⊆ S.Ω j → fineSet S X ⊆ W →
    ∀ α₀ : ℝ, 0 < α₀ → α₀ ≤ c → (S.L : ℝ) ^ 2 * α₀ ≤ c → (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * α₀)) ≤ c →
      Q.P.C_d' * (2 * α₀) ≤ Q.P.aV1' → 2 * α₀ ≤ Q.P.aV1 →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
        hs ((plaq U μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k j) ^ 2) →
      (∀ B : CoverGridBox, PairBox S X j B →
        BoxGauge (G := G) S (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U)) j B
          (boxSide S j B / sp S.L S.k j * Q.Br * α₀)) →
      (∀ μ x, x ∈ bondsOf (fineSet S X) μ → sp S.L S.k j ^ 3 * ‖current (aC S) hG U μ x‖ ≤ α₀) →
      (∀ m, 1 ≤ m → m ≤ j → ∀ (hmk : m ≤ S.k) (Z : Set (Tor (ellT S.L S.mT))), Z ⊆ X →
        ∀ j', 1 ≤ j' → Q.mc + j' ≤ S.mT + S.k → IsCubeUnion S (gridSide S (S.L ^ Q.mc) j') Z →
        ∃ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.carrier) ∧
          FixesDetermining (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) u ∧
          ∀ μ x, x ∈ bondsOf (fineSet S Z) μ →
            derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z U U μ x = (U.gauge u) μ x) ∧
      ∀ α₁ : ℝ, 0 < α₁ → PairSpaceRep Q j X α₀ α₁ α₀ (restrictPair S X U (current (aC S) hG U))
        (restrictSupport S (fineSet S X) U) 0 := by
  classical
  obtain ⟨cL, hcL, hLCM1⟩ := supported_regular_data_of_uniform_plaq G hGc h hh
  obtain ⟨cmem, hcmem, hMem⟩ := layerData_mem G hGc h hh
  obtain ⟨cSmall, hcSmall, hChart⟩ := supportChart_exists_eps G hG hGc hconn h hh
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨min (min cL cmem) cSmall, lt_min (lt_min hcL hcmem) hcSmall, ?_⟩
  intro S hSh Q hP hM hϱ hRMS W hcolW U hReg hCrit j hjk X hXj hXW α₀ hα₀ hαc hαLc hαBc hadm haV1 hPl hBox hJ
  have hαL : α₀ ≤ cL := hαc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hαm : (S.L : ℝ) ^ 2 * α₀ ≤ cmem := hαLc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hαs : (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * α₀)) ≤ cSmall := hαBc.trans (min_le_right _ _)
  have hLCM1' := fun T (hT : hS T = hS S) => hLCM1 T (hT.trans hSh)
  have hMem' := fun T (hT : hS T = hS S) => hMem T (hT.trans hSh)
  have hChart' := fun Q' (hT : hS Q' = hS S) => hChart Q' (hT.trans hSh)
  refine ⟨fun m hm1 hmj hmk Z hZX j' hj' hj'k hZ => (critical_derived_gauge hGc hconn S Q hP hM hϱ hRMS hLCM1'
    hMem' hChart' hcolW U hReg.1 hReg.2 hCrit hjk X
      hXj hXW hα₀ hαL hαm hαs hadm haV1 hPl hm1 hmj hmk Z hZX hj' hj'k hZ).2,
    fun α₁ hα₁ => ?_⟩
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hJl : ∀ μ x, current (aC S) hG U μ x ∈ G.lieC :=
    fun μ x => current_mem (aC S) hG (fun μ' x' => hComplex (hReg.1 μ' x')) μ x
  have hz : formValue S X (0 : XBonds S X → Mat) = 0 := by
    funext i x; simp [formValue]
  have hD := derived_bounds_critical hGc hconn hComplex S Q hP hM hϱ hRMS hLCM1' hMem' hChart' hcolW U hReg.1 hReg.2 hCrit hjk X
      hXj hXW hα₀ hαL hαm hαs hadm haV1 hPl hJ
  refine
    { second_mem := fun b => hJl b.val.1 b.val.2
      rep := fun b => by simp [restrictPair]
      real_mem := fun b => hReg.1 b.val.1 b.val.2
      real_plaq := fun μ ν x hne hPq => by
        rw [plaq_restrict_eq (S := S) (X := X) U hPq]; exact hPl μ ν x hne hPq
      real_boxes := hBox
      form_mem := fun _ => (G.lieCSubmodule hG).zero_mem
      form_sup := ?_
      form_grad := ?_
      plaq_bound := fun μ ν x hne hPq => by
        show hs ((plaq (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U)) μ ν x : Mat) - 1) ≤ _
        rw [plaq_restrict_eq (S := S) (X := X) U hPq]; exact hPl μ ν x hne hPq
      second_size := second_size_of_bound S hG Q.βd X _ (current (aC S) hG U) hα₀.le hJl hJ
      derived := DerivedBounds.anti_congr subset_rfl
        (fun μ x hx => (support_config_value_on S _ U μ x hx).symm)
        (fun μ x hx => (support_config_value_on S _ U μ x hx).symm) hD }
  · rw [hz]
    have : sup1On S X (0 : Form1 N (SequenceAverages.N0 S)) ≤ 0 :=
      (supOn_le_iff le_rfl).2 fun _ _ => by simp
    nlinarith
  · rw [hz]
    have : supGradOn S X (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U))
        (0 : Form1 N (SequenceAverages.N0 S)) ≤ 0 :=
      (supOn_le_iff le_rfl).2 fun _ _ => by simp [Transports.gradU, Dfw, Ad]
    nlinarith [sq_nonneg (sp S.L S.k j)]

/-- **`lem:critical-membership`** (see the module documentation). -/
theorem critical_membership (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ (Q : PairSetting hG S), Q.P.Good →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.ϱ ≤ Q.layer.ϱb → 2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ {W : Set (Site (SequenceAverages.N0 S))}, SupportCollar S W →
    ∀ (U : Config N (SequenceAverages.N0 S)), RegularOn S hG W U Q.P.aV0 → CriticalField S hG U →
    ∀ (j : ℕ), j ≤ S.k → ∀ (X : Set (Tor (ellT S.L S.mT))), X ⊆ S.Ω j → fineSet S X ⊆ W →
    ∀ α₀ : ℝ, 0 < α₀ → α₀ ≤ c → (S.L : ℝ) ^ 2 * α₀ ≤ c → (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * α₀)) ≤ c →
      Q.P.C_d' * (2 * α₀) ≤ Q.P.aV1' → 2 * α₀ ≤ Q.P.aV1 →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
        hs ((plaq U μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k j) ^ 2) →
      (∀ B : CoverGridBox, PairBox S X j B →
        BoxGauge (G := G) S (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U)) j B
          (boxSide S j B / sp S.L S.k j * Q.Br * α₀)) →
      (∀ μ x, x ∈ bondsOf (fineSet S X) μ → sp S.L S.k j ^ 3 * ‖current (aC S) hG U μ x‖ ≤ α₀) →
      (∀ m, 1 ≤ m → m ≤ j → ∀ (hmk : m ≤ S.k) (Z : Set (Tor (ellT S.L S.mT))), Z ⊆ X →
        ∀ j', 1 ≤ j' → Q.mc + j' ≤ S.mT + S.k → IsCubeUnion S (gridSide S (S.L ^ Q.mc) j') Z →
        ∃ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.carrier) ∧
          FixesDetermining (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) u ∧
          ∀ μ x, x ∈ bondsOf (fineSet S Z) μ →
            derivedMinimiser S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z U U μ x = (U.gauge u) μ x) ∧
      ∀ α₁ : ℝ, 0 < α₁ → restrictPair S X U (current (aC S) hG U) ∈ pairSpace Q j X α₀ α₁ α₀ := by
  obtain ⟨c, hc, hrep⟩ := critical_membership_rep G hG hGc hconn h hh
  refine ⟨c, hc, fun S hSh Q hP hM hϱ hRMS W hcolW U hReg hCrit j hjk X hXj hXW α₀ hα₀ hαc hαLc hαBc hadm haV1 hPl hBox hJ => ?_⟩
  obtain ⟨h1, h2⟩ := hrep S hSh Q hP hM hϱ hRMS hcolW U hReg hCrit j hjk X hXj hXW α₀ hα₀ hαc hαLc hαBc hadm haV1 hPl hBox hJ
  exact ⟨h1, fun α₁ hα₁ => ⟨_, _, h2 α₁ hα₁⟩⟩

end RetainedSmallField
end CoreLean

end
