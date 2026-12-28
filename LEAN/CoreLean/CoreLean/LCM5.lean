module

public import CoreLean.LP4a
public import CoreLean.LP4c
public import CoreLean.LP4j
public import CoreLean.LCM2
public import CoreLean.LCM3
public import CoreLean.LCM4
public import CoreLean.LDR3

@[expose] public section

/-! # `lem:critical-membership`, LCM5: the condition (iv) at a critical configuration

Proof of `lem:critical-membership`: "In (iv) the two configurations coincide, and for `1 ≤ m ≤ j` and a union `Z ⊂ X`
of cubes of `π_{m-1}`, whose side `Ma_{m-1}` is a multiple of `M_ca_m`, the first assertion, with
`eq:current-covariance` and Lemma `lem:norms`(iii), shows that the norms of the plaquettes and of the current of
`U_{m,Z}(U; U)` are those of `U` on `Z`. The first are at most `α₀(a₀/a_j)² = (a_m/a_j)²α₀(a₀/a_m)²`, and
`a_m³‖J(U)‖_∞ ≤ (a_m/a_j)³α₀`; since `a_m ≤ a_j`, both are at most the bounds `eq:pair-space-derived`."
For each such `m` and `Z`: the minimal sequence of `Z` of order `m` has the collar of the supports (`gridSide_eq_mc`,
`minimal_support_collar`); the data of `U|_Z` lie in `G` (`layerData_mem`) and are regular with `2α₀` (LCM1); the
deviation of `U` from itself is defined and `0`; so the hypotheses of the derived configuration hold with `ε₁ = 2α₀`.
The derived configuration is `(U|_Z)^u` on `Z` (LCM3, with the orbit of `DerivedConstants.Good`), and LCM2 gives the
norms on `Z^{∼−2}`.
* `spectrum_one_slitPlane`, `minimal_seq_facts`, `derived_bounds_critical`. -/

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

theorem spectrum_one_slitPlane : spectrum ℂ (1 : Mat) ⊆ Complex.slitPlane := by
  rw [spectrum.one_eq]
  intro z hz
  rw [Set.mem_singleton_iff] at hz
  rw [hz]
  exact Complex.one_mem_slitPlane

/-- **The minimal sequence of a union of cubes of `π_{m−1}`**: the collar of the supports, `2L ≤ RM₁`, the domains
above `m` empty. -/
theorem minimal_seq_facts {G : GaugeGroup N} {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S)
    (hR₂2 : 2 ≤ Q.P.R₂) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) {m : ℕ}
    (hm1 : 1 ≤ m) (hmk : m ≤ S.k) {Z : Set (Tor (ellT S.L S.mT))}
    (hZ : IsCubeUnion S (gridSide S (S.L ^ S.mM) (m - 1)) Z) :
    SupportCollar (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
      (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) ∧
    2 * (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).L ≤
      (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).R *
        (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).L ^
          (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).mM ∧
    (∀ i, m < i → (derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z).Ω i = ∅) ∧
    RetainedSupportWideCollar (derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z) Q.P.m₁ Q.P.R₂ Z := by
  obtain ⟨hMesh, -, hmc1, hmcM, -, -⟩ := pairSetting_geometry Q hR₂2 hM hϱ
  have hmcM' : Q.mc ≤ S.mM := by omega
  have hX : IsCubeUnion S (gridSide S (S.L ^ Q.mc) (S.mM - Q.mc + (m - 1))) Z := by
    rw [← gridSide_eq_mc S hmcM']; exact hZ
  have hj : 1 ≤ S.mM - Q.mc + (m - 1) := by omega
  have hjk : Q.mc + (S.mM - Q.mc + (m - 1)) ≤ S.mT + S.k := by have := S.mM_le; omega
  have hWide := minimal_support_collar S (m₁ := Q.P.m₁) hj hjk hmk Q.mc_le hX hMesh
  exact ⟨WalkFamilies.supportCollar_of_wide _ Q.m₁_le _ hWide hR₂2,
    WalkFamilies.reblock_two_L_le _ Q.m₁_le _ (by change 2 ≤ 27; norm_num) hmc1,
    fun i hi => minimalSeq_Ω_of_lt hmk Q.mc_le hi, hWide⟩

/-- **The condition (iv) of `def:pair-space` at a critical configuration** (see the module documentation). -/
theorem derived_bounds_critical {G : GaugeGroup N} {hG : G.LieInput} (hGc : IsClosed G.mats)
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
    {W : Set (Site (SequenceAverages.N0 S))} (hcolW : SupportCollar S W)
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ μ x, U μ x ∈ G.carrier)
    (hReg : RetainedBaseFieldBounds (S := S) hG W U Q.P.aV0) (hCrit : CriticalField S hG U)
    {j : ℕ} (hjk : j ≤ S.k) (X : Set (Tor (ellT S.L S.mT))) (hXj : X ⊆ S.Ω j) (hXW : fineSet S X ⊆ W)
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
  have hR₂2 : 2 ≤ Q.P.R₂ := by have := S.three_le_L; nlinarith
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
  obtain ⟨u, hu, -, hrel⟩ := critical_derived_self (Q := derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z) (P := Q.P)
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
    have h1 : (sp S.L S.k m / sp S.L S.k j) ^ 2 ≤ sp S.L S.k m / sp S.L S.k j := by nlinarith
    nlinarith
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

end RetainedSmallField
end CoreLean

end
