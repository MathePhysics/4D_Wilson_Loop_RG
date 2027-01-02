module

public import CoreLean.WilsonLoop.Core.ChainCentreArgument
public import CoreLean.WilsonLoop.Core.ChainSecondArgument
public import CoreLean.WilsonLoop.Core.ChainSecondFrame
public import CoreLean.WilsonLoop.Core.ChainSecondMove
public import CoreLean.WilsonLoop.Core.ChainSecondTransform
public import CoreLean.WilsonLoop.Core.MovedConfigAverages

/-!
# The regular data of the second configuration

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:second-configuration`, "The
regular data and the link": at the centre of the chain the data of the second link are
`h₀𝖥^rh₀⁻¹` for the transformation `h₀` of the reference field and data `𝖥^r` near the averages of
the reference field.

## Main statements

* `DomainSeq.exists_averagesAgree_of_mem_regularFields`: the averages of a regular gauge field are
  the holomorphic ones on the layers of another sequence.
* `DomainSeq.exists_complexAverage_eq_of_two_moves`: the averages of `e^{ia₀I}e^{ia₀A}U`.
* `Label.AreSmallOld.exists_isLinkCentre_secondLink`: the regular data of `c₂` are the centre of a
  link.

## References

* Core, `prop:second-configuration` (the proof), `eq:link-data`, `lem:chain-link`,
  `def:chain-pair`(iv).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo CubeGrid SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Averages -/

namespace DomainSeq

/-- **The averages of a regular gauge field are the holomorphic averages** (Core, `def:average`,
`lem:average-domain`(ii)) on the bonds of the layers of a sequence `D'` with both ends in `Y'`, if
the field is regular on `W` for a sequence `D` with a small constant, and these bonds meet the
domains of `D` of the same order and have their blocks in `W'`. -/
theorem exists_averagesAgree_of_mem_regularFields {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
      {R R' : ℕ} (D : DomainSeq S e he R) {D' : DomainSeq S e' he' R'}, 2 * S.L ≤ R * S.L ^ e →
      ∀ {W Y' : Finset (Site S.size)} {hG : G.LieInput} {U : GField G S.size} {α : ℝ}, 0 ≤ α →
      α ≤ c → SupportField.restrict W U ∈ regularFields D W hG α →
      (∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi Y' →
        b ∈ S.bondsMeeting i hi (D.Ω i) ∧ S.bondCells hi b ⊆ W) → D'.AveragesAgree hr Y' U := by
  obtain ⟨c, hc, H⟩ := exists_fieldAverage_extend_eq_complexAverage hr L
  refine ⟨c, hc, fun hS _ _ _ _ _ _ D D' hRM W Y' hG U α hα hαc hU hD i hi b hb hbY ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hD i hi b hb hbY
  have h := H hS D hRM hG hα hαc hU rfl U hi b h₁ h₂
  rw [SupportField.extend_restrict] at h
  exact h.symm

/-- **The averages of `e^{ia₀I}e^{ia₀A}U`** (Core, `prop:relative-average-order`(vi) with
`lem:average-domain`(ii), as the proof of `prop:second-configuration` uses it): there are `c > 0`
and `K ≥ 1`, depending on `G`, `r` and `L`, such that for a gauge field `U` which is regular on `X`
with a constant `α ≤ c`, and forms `A`, `I` with values in `𝔤^c` and with `a_i‖A‖ ≤ t₁`,
`a_i‖I‖ ≤ t₂` on the layers in `Y`, `t₁ + t₂ ≤ c`, the average `M^i` of `e^{ia₀I}e^{ia₀A}U` is
`e^{iB}M^i(U)` with `B` in `𝔤^c` and `‖B‖ ≤ K(t₁ + t₂)`, and it is defined, at a bond which meets
`Ω_i` and has its blocks in `X ∩ Y`. -/
theorem exists_complexAverage_eq_of_two_moves {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT}
      {R : ℕ} (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e → ∀ {X Y : Finset (Site S.size)}
      {U : GField G S.size} {α : ℝ}, 0 ≤ α → α ≤ c →
      SupportField.restrict X U ∈ regularFields D X hG α → ∀ {A I : Form1 N S.size}
      {W : Config N S.size} {t₁ t₂ : ℝ}, 0 ≤ t₁ → 0 ≤ t₂ → t₁ + t₂ ≤ c →
      (∀ b ∈ bondsIn Y, A b.1 b.2 ∈ G.lieC ∧ D.spacingAt b.2 * ‖A b.1 b.2‖ ≤ t₁) →
      (∀ b ∈ bondsIn Y, I b.1 b.2 ∈ G.lieC ∧ D.spacingAt b.2 * ‖I b.1 b.2‖ ≤ t₂) →
      EqOnBondsIn Y W (expMul (S.spacing 0 : ℂ) I (expMul (S.spacing 0 : ℂ) A U.toConfig)) →
      ∀ {i : ℕ} (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)}, b ∈ S.bondsMeeting i hi (D.Ω i) →
      S.bondCells hi b ⊆ X → S.bondCells hi b ⊆ Y →
      S.IsAverageDefined i hi W b ∧
      ∃ B ∈ G.lieC, ‖B‖ ≤ K * (t₁ + t₂) ∧ S.complexAverage i hi W b.1 b.2 =
        expU (Complex.I • B) * (fieldAverage S hr i hi U b.1 b.2 : GLN) := by
  classical
  obtain ⟨c, hc, C₃, hC₃, H⟩ := exists_isMoveOn_fieldAverage hr hG L
  rcases Nat.eq_zero_or_pos L with hL0 | hL0
  · refine ⟨1, one_pos, 1, le_rfl, fun {S} hS ↦ absurd S.L_pos ?_⟩
    omega
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  refine ⟨min (c / (L : ℝ) ^ 2) (min (c / (2 * L)) (1 / 256)), by positivity, C₃ * (2 * L),
    by nlinarith, ?_⟩
  intro S hS hmT e he R D hRM X Y U α hα hαc hU A I W t₁ t₂ ht₁ ht₂ ht hA hI hW i hi b hb hbX hbY
  simp only [le_min_iff] at hαc ht
  subst hS
  -- the form of the product
  set P : Form1 N S.size := fun μ x ↦ if (μ, x) ∈ bondsIn Y then ((S.spacing 0 : ℝ) : ℂ)⁻¹ •
    psi (((S.spacing 0 : ℝ) : ℂ) • I μ x) (((S.spacing 0 : ℝ) : ℂ) • A μ x)
      else 0 with hP
  have h₀ := S.spacing_pos 0
  have key (d) (hd : d ∈ bondsIn Y) : expU ((Complex.I * (S.spacing 0 : ℂ)) • P d.1 d.2) =
      expU ((Complex.I * (S.spacing 0 : ℂ)) • I d.1 d.2) *
        expU ((Complex.I * (S.spacing 0 : ℂ)) • A d.1 d.2) ∧ P d.1 d.2 ∈ G.lieC ∧
      D.spacingAt d.2 * ‖P d.1 d.2‖ ≤ 2 * (t₁ + t₂) := by
    obtain ⟨hA₁, hA₂⟩ := hA d hd
    obtain ⟨hI₁, hI₂⟩ := hI d hd
    have hs : S.spacing 0 ≤ D.spacingAt d.2 := S.spacing_monotone (Nat.zero_le _)
    have small {M : Mat} {η : ℝ} (hM : D.spacingAt d.2 * ‖M‖ ≤ η) : S.spacing 0 * ‖M‖ ≤ η :=
      (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans hM
    obtain ⟨g₁, g₂, g₃⟩ := RetainedSmallField.psi_bond hG h₀ (A := I d.1 d.2) (z := A d.1 d.2)
      ((small hI₂).trans (by linarith)) ((small hA₂).trans (by linarith)) hI₁ hA₁
    have hPd : P d.1 d.2 = ((S.spacing 0 : ℝ) : ℂ)⁻¹ • psi
        (((S.spacing 0 : ℝ) : ℂ) • I d.1 d.2) (((S.spacing 0 : ℝ) : ℂ) • A d.1 d.2) :=
      ite_eq_left hd
    rw [hPd]
    refine ⟨g₁, g₂, ?_⟩
    set Q := ((S.spacing 0 : ℝ) : ℂ)⁻¹ • psi
        (((S.spacing 0 : ℝ) : ℂ) • I d.1 d.2) (((S.spacing 0 : ℝ) : ℂ) • A d.1 d.2)
    have g₄ : ‖Q‖ ≤ 2 * ‖I d.1 d.2‖ + ‖A d.1 d.2‖ := by
      have e₁ : Q = Q - A d.1 d.2 - I d.1 d.2 + A d.1 d.2 + I d.1 d.2 := by abel
      have e₂ := norm_add₃_le (a := Q - A d.1 d.2 - I d.1 d.2) (b := A d.1 d.2) (c := I d.1 d.2)
      rw [← e₁] at e₂
      have e₃ := mul_le_mul_of_nonneg_right ((small hA₂).trans (by linarith : t₁ ≤ 1 / 256))
        (norm_nonneg (I d.1 d.2))
      linarith
    have := mul_le_mul_of_nonneg_left g₄ (D.spacingAt_pos d.2).le
    linarith
  have hPn (μ x) : S.spacing (D.toDomSeq.sc x) * ‖P μ x‖ ≤ 2 * (t₁ + t₂) := by
    by_cases hd : (μ, x) ∈ bondsIn Y
    · exact (key _ hd).2.2
    · rw [hP]
      simp only [hd, ite_false, norm_zero, mul_zero]
      positivity
  have hbU := S.isUnion_bondCells hi b
  have hplaq : ∀ d ∈ S.bondsWithin i hi (S.bondCells hi b),
      S.PlaqLeOnBlocks hi d U ((S.L : ℝ) ^ 2 * α) := fun d hd x ν κ hx ↦ by
    have hd' := Scales.mem_bondsWithin.1 hd
    have h := D.plaqLeOnBlocks_extend_of_mem_regularFields hRM hα hU U hi hb hbX
    rw [SupportField.extend_restrict] at h
    exact h x ν κ (hx.trans (S.bondCells_subset hi hbU hd'.1 hd'.2))
  have hnorm := Scales.normLeOnBlocks_spacing_smul_iff.1
    (D.normLeOnBlocks_of_mem_bondsMeeting hRM hPn hi hb)
  have hbb : b ∈ S.bondsWithin i hi (S.bondCells hi b) :=
    Scales.mem_bondsWithin.2 ⟨S.centre_mem_bondCells_left hi b, S.centre_mem_bondCells_right hi b⟩
  obtain ⟨hmove, hdef⟩ := H rfl hmT hbU (U := U) (α := (S.L : ℝ) ^ 2 * α) (by positivity)
    ((le_div_iff₀' (by positivity)).1 hαc.1) hplaq (A := P) (t := S.L * (2 * (t₁ + t₂)))
    (by have := (le_div_iff₀ (by positivity)).1 ht.2.1; linarith)
    (fun d hd ↦ ⟨(key d (bondsIn_mono hbY hd)).2.1,
      hnorm d.1 d.2 (mem_bondsIn.1 hd).1 (mem_bondsIn.1 hd).2⟩) (W := W)
    (fun d hd ↦ by
      rw [hW d (bondsIn_mono hbY hd), expMul, expMul, moveC, Pi.smul_apply, Pi.smul_apply,
        smul_smul, (key d (bondsIn_mono hbY hd)).1, mul_assoc])
  obtain ⟨B, hB, hBn, hBe⟩ := hmove b hbb
  exact ⟨hdef b hbb, B, hB, hBn.trans_eq (by ring), hBe⟩

end DomainSeq

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L}

/-! ### The layers of the second link -/

section Layers

variable {𝔟 : BoundaryParams C G} {Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {i : ℕ} {hi : i ≤ C.k}
  {b : Fin 4 × Site (C.cellNum i)}

omit [NeZero N] [CompactSpace G.carrier] in
/-- The layers of the second link have an index of at most `n`. -/
theorem le_of_mem_layerBonds_outerSeqOn {Y₀ : Finset (Site C.size)}
    (hb : b ∈ (h𝒳.outerSeqOn 𝔟 hL Y₀).layerBonds i hi) : i ≤ n :=
  DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb

omit [NeZero N] [CompactSpace G.carrier] in
/-- A bond of a layer of the second link in `Y₂ ∖ 𝒲₂` meets the domain of the new sequence of the
same order, and its blocks lie in `Y₂`. -/
theorem mem_bondsMeeting_chainNewSeq_of_outerSeqOn
    (hb : b ∈ (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites Y₂)) :
    b ∈ C.bondsMeeting i hi ((h𝒳.chainNewSeq hL).Ω i) ∧
      C.bondCells hi b ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ := by
  have hin := le_of_mem_layerBonds_outerSeqOn hb
  have hbY' := Scales.mem_bondsWithin.1 hbY
  refine ⟨Scales.bondsMeeting_mono (((h𝒳.secondSetting 𝔟 hL
    ((C.pi n ℓ.ord_le).unionSites Y₂)).Ω_subset i).trans (chainOldΩ_subset_chainNewΩ i)) ?_,
    C.bondCells_subset hi ((isUnion_cells_unionSites ℓ Y₂).of_dvd (Scales.grid_side_dvd _ _ hin))
      hbY'.1 hbY'.2⟩
  have h := ((DomainSeq.mem_layerBonds _).1 hb).1
  exact Scales.mem_bondsMeeting.2 h

omit [NeZero N] [CompactSpace G.carrier] in
/-- The blocks of a bond of a layer of the second link lie in `Y₂ ∩ (W' ∪ 𝒵)`, if its ends do. -/
theorem bondCells_subset_of_outerSeqOn
    (hb : b ∈ (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi
      ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳))) :
    C.bondCells hi b ⊆
      (C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) :=
  subset_inter (mem_bondsMeeting_chainNewSeq_of_outerSeqOn hb
      (Scales.bondsWithin_mono inter_subset_left hbY)).2
    ((h𝒳.hasCollar_linkSupport_union hL).bondCells_subset_of_mem_layerBonds C.two_mul_L_le_mul_pow_eM
      (fun j ↦ ((h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Ω_subset j).trans
        (chainOldΩ_subset_chainNewΩ j)) hb (Scales.bondsWithin_mono inter_subset_right hbY))

omit [NeZero N] [CompactSpace G.carrier] in
/-- The same for the new sequence localised to `Y₃`. -/
theorem mem_bondsMeeting_newSeqOn_of_outerSeqOn {Y₃ : Finset (Site C.size)}
    (hY : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆ Y₃)
    (hb : b ∈ (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).layerBonds i hi)
    (hbY : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites Y₂)) :
    b ∈ C.bondsMeeting i hi ((h𝒳.newSeqOn 𝔟 hL Y₃).Ω i) := by
  have hbY' := Scales.mem_bondsWithin.1 hbY
  exact Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1
    (mem_bondsMeeting_chainNewSeq_of_outerSeqOn hb hbY).1).imp
      (mem_newSeqOn_Ω_iff hY hbY'.1 (by simp)).2 (mem_newSeqOn_Ω_iff hY hbY'.2 (by simp)).2)

omit [NeZero N] [CompactSpace G.carrier] in
/-- The units of the new sequence are at most `a_n`. -/
theorem spacingAt_chainNewSeq_le (x : Site C.size) :
    (h𝒳.chainNewSeq hL).spacingAt x ≤ C.spacing n :=
  C.spacing_monotone (DomainSeq.sc_le_of_notMem (by rw [chainNewSeq_Ω_succ]; exact notMem_empty _))

end Layers

/-! ### The first configuration at the centre -/

section Centre

variable {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Zr : MinimiserCentre G C.toScales}
  {Z : ℓ.ChainCentre G} {t : ℝ}

/-- **The first configuration at the centre is the field of the centre** (Core, the last sentence of
`def:chain-pair`), under the hypotheses of `prop:first-configuration` on the centre. -/
theorem IsFirstCentre.firstConfig_arguments (hZ : h𝒳.IsFirstCentre hL 𝔫 R s ν Y z Zr Z t)
    {Wp : Finset (Site C.size)}
    (hYp : (C.pi n ℓ.ord_le).unionSites Y ∩ (Wp ∪ ℓ.treatedRegion 𝒳) =
      (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳))
    (hav : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).AveragesAgree
      𝔫.cubeTest.hr ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) Z.base) :
    h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp ((C.pi n ℓ.ord_le).unionSites Y) Z Z.arguments =
      Z.field₃.toConfig := by
  rw [firstConfig, hYp]
  exact DomainSeq.linkMinimiser_zero hZ.isRegularCentre.isBase rfl hav.outer fun i hi b hb hbY _ ↦
    pairBoxData_toConfig_apply _ (hav i hi b hb hbY)

end Centre

/-! ### The data of the second link near the averages of the reference field -/

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The bonds on which `𝒜°` does not vanish lie in the boxes** (Core,
`prop:second-configuration`): the cut-off `θ_∂` vanishes at the sites far from the hole, the hole is
deep in the boxes, and `𝔞` vanishes off the boxes of the components in the domain. -/
theorem mem_bondsIn_or_innerForm_eq_zero (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hL : 28 ≤ C.L) {eMc : ℕ} (he : eMc + 2 ≤ C.eM) {Y : Finset (C.pi n ℓ.ord_le).Idx}
    {θ : Site C.size → ℝ} (hθ : IsHoleCutoff C.toScales eMc (P.oldOrder n)
      (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ) (v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (d : Fin 4 × Site C.size) :
    (∃ X ∈ 𝒳, X ⊆ Y ∧ d ∈ bondsIn (ℓ.treatedBox P.toOperationParams X)) ∨
      ∀ 𝔞 : Form1 N C.size, (∀ x, (∀ X ∈ 𝒳, X ⊆ Y → x ∉ ℓ.treatedBox P.toOperationParams X) →
        ∀ μ, 𝔞 μ x = 0) → innerForm θ v 𝔞 d.1 d.2 = 0 := by
  by_cases hx : d.2 ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
    (8 * C.L ^ eMc * C.L ^ P.oldOrder n)
  swap
  · exact .inr fun 𝔞 _ ↦ innerForm_eq_zero hθ hx _
  by_cases hbox : ∃ X ∈ 𝒳, X ⊆ Y ∧ d.2 ∈ ℓ.treatedBox P.toOperationParams X
  · obtain ⟨X, hX, hXY, hxX⟩ := hbox
    refine .inl ⟨X, hX, hXY, mem_bondsIn.2 ⟨hxX, (h𝒳.mem_treatedBox_of_dinf_le hL he hX hxX hx
      ?_).1⟩⟩
    have h₀ : 0 < C.L ^ eMc * C.L ^ P.oldOrder n := mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
    have := dinf_add_unit d.2 d.1
    rw [Blocks.dinf_comm] at this
    exact this.trans (by rw [mul_assoc]; omega)
  · push Not at hbox
    exact .inr fun 𝔞 h𝔞 ↦ by simp [innerForm, h𝔞 _ hbox, Ad]

omit [NeZero N] [CompactSpace G.carrier] in
/-- `a_n ‖𝒜°‖ ≤ t` for a form `𝔞` as in `IsSecondFrame`, which vanishes off the boxes. -/
theorem IsSecondFrame.mul_norm_innerForm_le {𝔟 : BoundaryParams C G}
    {Y : Finset (C.pi n ℓ.ord_le).Idx} {Y₃ : Finset (Site C.size)} {W c₃ U : Config N C.size}
    {VΛ : Config N (C.cellNum n)} {V₀ : ComplexData N C.toScales} {θ : Site C.size → ℝ}
    {u₀ k₃ v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔞 : Form1 N C.size} {t δ : ℝ}
    (F : h𝒳.IsSecondFrame 𝔟 hL Y Y₃ W c₃ U VΛ V₀ θ u₀ k₃ v 𝔞 t δ) (ht : 0 ≤ t)
    (h𝔞 : ∀ x, (∀ X ∈ 𝒳, X ⊆ Y → x ∉ ℓ.treatedBox P.toOperationParams X) → ∀ μ, 𝔞 μ x = 0)
    (μ : Fin 4) (x : Site C.size) : C.spacing n * ‖innerForm θ v 𝔞 μ x‖ ≤ t := by
  rcases mem_bondsIn_or_innerForm_eq_zero (Y := Y) h𝒳 hL 𝔟.eMc_add_two_le F.isHoleCutoff v (μ, x)
    with ⟨X, hX, hXY, hb⟩ | h
  · refine le_trans ?_ (F.form_le hX hXY hb).2
    refine mul_le_mul_of_nonneg_left ?_ (C.spacing_pos n).le
    rw [innerForm, norm_neg, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (F.isHoleCutoff.mem_Icc x).1,
      G.opNorm_Ad (inv_mem (F.gauge_mem hX hXY (mem_bondsIn.1 hb).1))]
    exact mul_le_of_le_one_left (norm_nonneg _) (F.isHoleCutoff.mem_Icc x).2
  · rwa [h 𝔞 h𝔞, norm_zero, mul_zero]

omit [CompactSpace G.carrier] [NeZero N] in
/-- **Data `h₀(c₋)⁻¹ 𝖣(c) h₀(c₊)` near `V`**, for `𝖣(c) = (wh₀)(c₋) p V (wh₀)(c₊)⁻¹` with `p` and
the values of `w` in `G^c` and near `1`, and `V` and the values of `h₀` in `G`: the quotient by `V`
lies in `G^c` and is near `1`. -/
private theorem quotient_mem_and_norm_sub_one_le {g g' V w w' p d : GLN} {ρ : ℝ} (hρ : ρ ≤ 1 / 4)
    (hg : g ∈ G.carrier) (hg' : g' ∈ G.carrier) (hV : V ∈ G.carrier) (hw : w ∈ G.complexified)
    (hw' : w' ∈ G.complexified) (hp : p ∈ G.complexified) (nw : ‖(w : Mat) - 1‖ ≤ ρ)
    (nw' : ‖(w' : Mat) - 1‖ ≤ ρ) (np : ‖(p : Mat) - 1‖ ≤ ρ)
    (hd : d = w * g * (p * V) * (w' * g')⁻¹) :
    g⁻¹ * d * g' * V⁻¹ ∈ G.complexified ∧ ‖((g⁻¹ * d * g' * V⁻¹ : GLN) : Mat) - 1‖ ≤ 8 * ρ := by
  have hconj {a : GLN} (ha : a ∈ G.carrier) (c : GLN) :
      ‖((a * c * a⁻¹ : GLN) : Mat) - 1‖ = ‖(c : Mat) - 1‖ :=
    LatticePaths.norm_conj_sub_one' (G.unitary _ ha)
  have hg₁ := inv_mem hg
  have hg₂ := G.carrier.mul_mem hV (inv_mem hg')
  have e : g⁻¹ * d * g' * V⁻¹ = (g⁻¹ * w * g⁻¹⁻¹) * p * ((V * g'⁻¹) * w'⁻¹ * (V * g'⁻¹)⁻¹) := by
    rw [hd]; group
  rw [e]
  refine ⟨mul_mem (mul_mem (GaugeGroup.conj_mem_complexified hg₁ hw) hp)
    (GaugeGroup.conj_mem_complexified hg₂ (inv_mem hw')), ?_⟩
  rw [Units.val_mul, Units.val_mul]
  have hρ₀ := (norm_nonneg _).trans np
  refine (norm_mul_mul_sub_one_le ((hconj hg₁ w).trans_le nw) np ((hconj hg₂ w'⁻¹).trans_le
    (Units.norm_inv_sub_one_le_two_mul _ nw' (by linarith)))).trans ?_
  nlinarith [mul_nonneg hρ₀ hρ₀, mul_nonneg (mul_nonneg hρ₀ hρ₀) (sub_nonneg.2 hρ),
    mul_nonneg hρ₀ (sub_nonneg.2 hρ)]

/-- **The regular data of the second configuration are those of a link** (Core, the proof of
`prop:second-configuration`, "The regular data and the link": "the data `𝖣₂^r` are `h₀𝖥^rh₀⁻¹` with
data `𝖥^r` near the averages of `U`"): there are `c > 0` and `K ≥ 1`, depending on `G`, `r` and `L`,
such that the following holds at a centre with the hypotheses of `prop:first-configuration`.  Let
the first configuration at the centre be `(e^{ia₀𝔶}W₀)^{k₃}` on `Y₂` with a form `𝔶` for which
`e^{ia₀𝔶}W₀ = e^{ia₀A}U` with `a_i‖A‖ ≤ q`; let the frame of the second link at the centre hold
with the constants `t` and `δ`; and let its transformation be `eh₀` with values of `e` in `G^c` and
`‖e - 1‖ ≤ η`.  If `q`, `t`, `δ` and `η` are at most `c`, then the data of the second link at the
centre are those of a link with the transformation `h₀`, the number `ϑ_f` being
`K(q + t + δ + η)`.

That the field of the first link at the centre is regular, with a constant `α₃ ≤ c`, and that the
data of the second link are regular data with their minimal configuration (`IsRegularCentre`), are
hypotheses and are not proved here.  In the Core they are part of "the second configuration is
defined"; in `MinimiserConstants.exists_isSecondConfig` the first follows from
`Label.AreSmallOld.IsFirstCentre`, and the second is a part of `Label.AreSmallOld.IsSecondCentre`.
-/
theorem exists_isLinkCentre_secondLink {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∀ {C : CubeSystem}, C.L = L → 2 ≤ C.mT → ∀ {n : ℕ}
      {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.cubeTest.r = r → 1 ≤ P.oldOrder n → P.oldOrder n < n →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s₀ : ℝ} {ν : FlowNumbers}
        {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx}
        {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
        {Zr : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G} {t₀ α₃ : ℝ}
        {Wp : Finset (Site C.size)}, ℓ.AreConfigDomains 𝒳 Wp Y₂ Y →
      0 ≤ t₀ → t₀ ≤ c → h𝒳.IsFirstCentre hL 𝔫 R s₀ ν Y z Zr Z t₀ → 0 ≤ α₃ → α₃ ≤ c →
      SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳))
          Z.field₃ ∈ regularFields
        (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y))
        ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳))
          𝔫.cubeTest.hG α₃ →
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.IsRegularCentre
        𝔫.cubeTest.hr 𝔫.cubeTest.hG
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y ν.a₀v ν.a₁v
          (h𝒳.secondLink 𝔫.toBoundaryParams hL Z) →
      ∀ {B : FlowBase N C.toScales} {y₃ A 𝔞 : Form1 N C.size} {θ : Site C.size → ℝ}
        {u₀ k₃ v : Site C.size → GLN} {q t δ η ϑf : ℝ}
        {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)},
      EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳))
        (expMul (C.spacing 0 : ℂ) y₃ B.config) (expMul (C.spacing 0 : ℂ) A Z.base.toConfig) →
      (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)),
        A b.1 b.2 ∈ G.lieC ∧
        (h𝒳.chainNewSeq hL).spacingAt b.2 * ‖A b.1 b.2‖ ≤ q) →
      h𝒳.IsSecondFrame 𝔫.toBoundaryParams hL Y₂ ((C.pi n ℓ.ord_le).unionSites Y)
        (expMul (C.spacing 0 : ℂ) y₃ B.config) (h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp
          ((C.pi n ℓ.ord_le).unionSites Y) Z Z.arguments) Z.base.toConfig Z.boxField.toConfig
            Z.cutReference.toComplex θ u₀ k₃ v 𝔞 t δ →
      (∀ x, (∀ X ∈ 𝒳, X ⊆ Y₂ → x ∉ ℓ.treatedBox P.toOperationParams X) → ∀ μ, 𝔞 μ x = 0) →
      (∀ x, v x ∈ G.carrier) →
      (∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳),
        ∃ w ∈ G.complexified, ‖(w : Mat) - 1‖ ≤ η ∧
        ℓ.secondTransform P.toOperationParams 𝒳 u₀ k₃ v x = w * h𝒳.secondReference
          𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y) h₀ v x) →
      0 ≤ q → 0 ≤ t → 0 ≤ δ → 0 ≤ η → q + t + δ + η ≤ c → K * (q + t + δ + η) ≤ ϑf →
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsLinkCentre
        𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf (SupportField.restrict _ Z.base)
        (h𝒳.secondReference 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y) h₀ v)
        (h𝒳.secondLink 𝔫.toBoundaryParams hL Z) := by
  obtain ⟨c₁, hc₁, hagree⟩ := DomainSeq.exists_averagesAgree_of_mem_regularFields hr L
  obtain ⟨c₂, hc₂, K₂, hK₂, htwo⟩ := DomainSeq.exists_complexAverage_eq_of_two_moves hr hG L
  obtain ⟨c₃, hc₃, K₃, hK₃, hexp⟩ := IsSecondFrame.exists_secondExponent hG L
  obtain ⟨c₄, hc₄, -, hmove⟩ := G.exists_isMoveOn_of_mem_sup
  obtain ⟨K₅, hK₅⟩ : ∃ K₅ : ℝ, K₅ = 4 * K₃ + 2 * K₂ := ⟨_, rfl⟩
  have hK₅₁ : 1 ≤ K₅ := by linarith
  refine ⟨min (min c₁ (min c₂ c₃)) (min (1 / (4 * K₅)) (c₄ / (8 * K₅))), by positivity, 16 * K₅,
    by linarith, ?_⟩
  intro C hCL hmT n ℓ P 𝒳 h𝒳 hL 𝔫 hr' h1 hn R s₀ ν Y Y₂ z Zr Z t₀ α₃ Wp hD ht₀ ht₀c hZ
    hα₃ hα₃c hZ₃ hZ₂ B y₃ A 𝔞 θ u₀ k₃ v q t δ η ϑf h₀ hWA hA F h𝔞 hv hh hq ht hδ hη hσ hϑ
  subst hr'
  simp only [le_min_iff] at ht₀c hα₃c hσ
  obtain ⟨⟨-, hσ₂, hσ₃⟩, hσ₄, hσ₅⟩ := hσ
  rw [le_div_iff₀ (by positivity)] at hσ₄ hσ₅
  set 𝔟 := 𝔫.toBoundaryParams
  set 𝔖 := h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂) with h𝔖
  set σ := q + t + δ + η with hσdef
  have hσ₀ : 0 ≤ σ := by positivity
  have hM : 2 * C.L ≤ 27 * C.L ^ C.eM := Nat.mul_le_mul (by norm_num)
    (Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _)
  have hMc : 2 * C.L ≤ 27 * C.L ^ 𝔟.eMc := Nat.mul_le_mul (by norm_num)
    (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
  obtain ⟨⟨hYc, hY⟩, -, hY₂, hYp⟩ := hD
  have hYY : (C.pi n ℓ.ord_le).unionSites Y₂ ⊆ (C.pi n ℓ.ord_le).unionSites Y :=
    ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans hY₂
  have hYX := (h𝒳.firstSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).Y_subset_X
  have hTT : (C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) ⊆
      (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) :=
    inter_subset_inter_right hYY
  have hSY {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
      (hbY : b ∈ C.bondsWithin i hi 𝔖.Y) :
      b ∈ C.bondsWithin i hi
        ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) :=
    Scales.bondsWithin_mono (inter_subset_inter sdiff_subset subset_union_left) hbY
  have hSY₂ {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
      (hbY : b ∈ C.bondsWithin i hi 𝔖.Y) :
      b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites Y₂) :=
    Scales.bondsWithin_mono inter_subset_left (hSY hbY)
  have hreg := hZ.isReferenceField.mem_regularFields
  -- the averages of `U` and of the field of the first link
  have hav₃ : (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).AveragesAgree 𝔫.cubeTest.hr
      ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) Z.base :=
    hagree hCL (h𝒳.chainNewSeq hL) hM ht₀ ht₀c.1.1 hreg fun i hi b hb hbY ↦ by
      refine ⟨Scales.bondsMeeting_mono ((h𝒳.firstSetting 𝔟 hL
        ((C.pi n ℓ.ord_le).unionSites Y)).Ω_subset i)
          (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hb).1),
        (bondCells_subset_firstSetting_Y (h𝒳 := h𝒳) (𝔟 := 𝔟) (hL := hL) hb hbY).trans hYX⟩
  have hav : (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).AveragesAgree
      𝔫.cubeTest.hr 𝔖.Y Z.base :=
    hagree hCL (h𝒳.chainNewSeq hL) hM ht₀ ht₀c.1.1 hreg fun i hi b hb hbY ↦
      ⟨(mem_bondsMeeting_chainNewSeq_of_outerSeqOn hb (hSY₂ hbY)).1,
        (bondCells_subset_of_outerSeqOn hb (hSY hbY)).trans (hTT.trans hYX)⟩
  have hav₂ : (h𝒳.outerSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).AveragesAgree
      𝔫.cubeTest.hr 𝔖.Y Z.field₃ :=
    hagree hCL (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)) hMc hα₃ hα₃c.1.1 hZ₃
      fun i hi b hb hbY ↦ ⟨mem_bondsMeeting_newSeqOn_of_outerSeqOn hY₂ hb (hSY₂ hbY),
        (bondCells_subset_of_outerSeqOn hb (hSY hbY)).trans hTT⟩
  have hcentre := hZ.firstConfig_arguments hYp hav₃
  set W := expMul (C.spacing 0 : ℂ) y₃ B.config with hW
  set J := ℓ.secondLinkArgument P.toOperationParams 𝒳 B y₃ 0 𝔞 θ u₀ k₃ v Z.cutReference.toComplex
    Z.base.toConfig with hJ
  set h := ℓ.secondTransform P.toOperationParams 𝒳 u₀ k₃ v with hh'
  set g := h𝒳.secondReference 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y) h₀ v with hg
  have hgG (x) : g x ∈ G.carrier := secondReference_mem hv x
  have hform (μ x) := F.innerForm_mem_lieC (P := P.toOperationParams) hG h𝔞 μ x
  have hzero := (G.lieCSubmodule hG).zero_mem
  -- the averages of the moves of `U`
  have hmoves {I : Form1 N C.size} (hI : ∀ b ∈ bondsIn
      ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)),
      I b.1 b.2 ∈ G.lieC ∧ (h𝒳.chainNewSeq hL).spacingAt b.2 * ‖I b.1 b.2‖ ≤ t) {i : ℕ}
      {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ 𝔖.D'.layerBonds i hi)
      (hbY : b ∈ C.bondsWithin i hi 𝔖.Y) : ∃ B' ∈ G.lieC, ‖B'‖ ≤ K₂ * σ ∧
        C.complexAverage i hi (expMul (C.spacing 0 : ℂ) I W) b.1 b.2 = expU (Complex.I • B') *
          (fieldAverage C.toScales 𝔫.cubeTest.hr i hi Z.base b.1 b.2 : GLN) := by
    have hb₁ := (mem_bondsMeeting_chainNewSeq_of_outerSeqOn hb (hSY₂ hbY)).1
    have hb₂ := bondCells_subset_of_outerSeqOn hb (hSY hbY)
    obtain ⟨-, B', h₁, h₂, h₃⟩ := htwo (S := C.toScales) hCL hmT (h𝒳.chainNewSeq hL) hM ht₀
      ht₀c.1.2.1 hreg hq ht (by linarith) hA hI (hWA.expMul (C.spacing 0 : ℂ) I) hi hb₁
      (hb₂.trans (hTT.trans hYX)) hb₂
    exact ⟨B', h₁, h₂.trans (by gcongr; linarith), h₃⟩
  -- the data of the link at a bond
  have key (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ 𝔖.D'.layerBonds i hi)
      (hbY : b ∈ C.bondsWithin i hi 𝔖.Y) : ∃ p ∈ G.complexified, ‖(p : Mat) - 1‖ ≤ K₅ * σ ∧
        ((h𝒳.secondLink 𝔟 hL Z).data i b.1 b.2 : GLN) = h ((C.cells i hi).centre b.2) *
          (p * (fieldAverage C.toScales 𝔫.cubeTest.hr i hi Z.base b.1 b.2 : GLN)) *
            (h ((C.cells i hi).centre (b.2 + unit _ b.1)))⁻¹ := by
    have hE := hexp hCL hmT (𝔟 := 𝔟) 𝔫.one_le_eMc h1 hn hYc hY hY₂ F ht (by linarith) hδ
      (by linarith) b hb hbY _ rfl
    have hdata : ((h𝒳.secondLink 𝔟 hL Z).data i b.1 b.2 : GLN) =
        (𝔖.linkData n ((C.pi n ℓ.ord_le).unionSites Y₂) J).transform h i b.1 b.2 := by
      rw [← F.linkData_eq_transform (H₂ := 0) h1 hn hYc hY hW hb hbY hE.2.2.2.2 fun _ d hd ↦ ?_,
        hcentre]
      · exact (DomainSeq.linkData_zero_eq_realLinkData hav₂.outer (fun j hj d hd hdY _ ↦
          pairCutData_toConfig_apply _ (hav j hj d hd hdY)) i hi b hb hbY).symm
      · have h0 : AdF1 (fun x ↦ (k₃ x)⁻¹) (0 : Form1 N C.size) = 0 := by
          funext μ x; simp [AdF1, Ad]
        rw [h0, DomainSeq.gaugedMove_zero, DomainSeq.gaugedMove_zero]
        exact F.config_eq d (bondsIn_mono (bondCells_subset_of_outerSeqOn hb (hSY hbY)) hd)
    rw [ComplexData.transform, dite_eq_left hi] at hdata
    suffices H : ∃ p ∈ G.complexified, ‖(p : Mat) - 1‖ ≤ K₅ * σ ∧
        𝔖.linkData n ((C.pi n ℓ.ord_le).unionSites Y₂) J i b.1 b.2 =
          p * (fieldAverage C.toScales 𝔫.cubeTest.hr i hi Z.base b.1 b.2 : GLN) by
      obtain ⟨p, hp, hp₁, hp₂⟩ := H
      exact ⟨p, hp, hp₁, hdata.trans (by rw [hp₂])⟩
    have hK₂σ : K₂ * σ ≤ K₅ * σ := by gcongr; linarith
    have hexpU {B' : Mat} {ρ : ℝ} (hB' : ‖B'‖ ≤ ρ) (hρ : ρ ≤ 1) :
        ‖((expU (Complex.I • B') : GLN) : Mat) - 1‖ ≤ 2 * ρ :=
      (norm_expU_I_smul_sub_one_le_two_mul (hB'.trans hρ)).trans (by linarith)
    by_cases hbB : b ∈ 𝔖.boundaryBonds n ((C.pi n ℓ.ord_le).unionSites Y₂) i hi
    · obtain ⟨B', h₁, h₂, h₃⟩ := hmoves (I := 0) (fun _ _ ↦ ⟨hzero, by simpa using ht⟩) hb hbY
      refine ⟨_, Subgroup.subset_closure ⟨B', h₁, rfl⟩, (hexpU h₂ (by linarith)).trans ?_, ?_⟩
      · nlinarith
      · rw [LocalisedSetting.linkData, ComplexData.piecewise_apply_of_mem hi hbB,
          Scales.complexAverages_of_le _ hi, ← h₃]
        have h0 : J.outer = 0 := by
          funext μ x; simp [hJ, secondLinkArgument]
        rw [h0, DomainSeq.gaugedMove_zero, expMul_zero_left]
        rfl
    · obtain ⟨B', h₁, h₂, h₃⟩ := hmoves (I := innerForm θ v 𝔞) (fun d _ ↦ ⟨hform d.1 d.2,
        (mul_le_mul_of_nonneg_right (spacingAt_chainNewSeq_le _) (norm_nonneg _)).trans
          (F.mul_norm_innerForm_le ht h𝔞 d.1 d.2)⟩) hb hbY
      have hEn : ‖J.exponent i b.1 b.2‖ ≤ K₃ * σ := by
        have hin : i ≤ n := le_of_mem_layerBonds_outerSeqOn hb
        rcases hin.lt_or_eq with hlt | heq
        · refine (hE.2.2.1 hlt).trans ((mul_le_of_le_one_right (by positivity)
            ((div_le_one (C.spacing_pos n)).2 (C.spacing_monotone hin))).trans ?_)
          gcongr; linarith
        · refine (hE.2.2.2.1 heq).trans ?_
          gcongr; linarith
      have hK₃σ : K₃ * σ ≤ K₅ * σ := by gcongr; linarith
      refine ⟨_, mul_mem (Subgroup.subset_closure ⟨J.exponent i b.1 b.2, hE.1, rfl⟩)
        (Subgroup.subset_closure ⟨B', h₁, rfl⟩), ?_, ?_⟩
      · have k₁ := hexpU hEn (by linarith)
        have k₂ := hexpU h₂ (by linarith)
        set p₁ := expU (Complex.I • J.exponent i b.1 b.2)
        set p₂ := expU (Complex.I • B')
        have e : ((p₁ * p₂ : GLN) : Mat) - 1 = ((p₁ : Mat) - 1) * p₂ + ((p₂ : Mat) - 1) := by
          push_cast; noncomm_ring
        have k₃ := norm_le_one_add_of_norm_sub_one_le (R := Mat) (by simp)
          (k₂.trans (by linarith : 2 * (K₂ * σ) ≤ 1))
        rw [e]
        refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
          (mul_le_mul k₁ k₃ (norm_nonneg _) (by positivity))) k₂).trans ?_)
        rw [hK₅]
        linarith
      · rw [LocalisedSetting.linkData, ComplexData.piecewise_apply_of_notMem hi hbB, mul_assoc,
          ← h₃, ← Scales.complexAverages_of_le _ hi]
        rfl
  -- the data `𝖥^r`
  refine ⟨hZ₂, fun x _ ↦ hgG _, ⟨fun i μ y ↦ if hi : i ≤ C.k then
    ⟨g ((C.cells i hi).centre y), hgG _⟩⁻¹ * (h𝒳.secondLink 𝔟 hL Z).data i μ y *
      ⟨g ((C.cells i hi).centre (y + unit _ μ)), hgG _⟩ else 1, fun i hi ↦ ?_,
        fun i hi b hb hbY ↦ ?_⟩, hZ.radius_le, hZ.bound_eq⟩
  swap
  · rw [ComplexData.transform, dite_eq_left hi, Data.toComplex_apply, Data.toComplex_apply,
      dite_eq_left hi]
    push_cast
    group
  have hρ : K₅ * σ ≤ 1 / 4 := by linarith
  have hρ' : 8 * (K₅ * σ) ≤ c₄ := by linarith
  have hηK : η ≤ K₅ * σ := (by linarith : η ≤ σ).trans (le_mul_of_one_le_left hσ₀ hK₅₁)
  have hquot (b : Fin 4 × Site (C.cellNum i))
      (hb : b ∈ 𝔖.D'.layerBonds i hi ∩ C.bondsWithin i hi 𝔖.Y) :
      (Data.averages 𝔫.cubeTest.hr ((SupportField.restrict 𝔖.X Z.base).extend 1)).toComplex i
          b.1 b.2 = (fieldAverage C.toScales 𝔫.cubeTest.hr i hi Z.base b.1 b.2 : GLN) ∧
      (g ((C.cells i hi).centre b.2))⁻¹ * ((h𝒳.secondLink 𝔟 hL Z).data i b.1 b.2 : GLN) *
          g ((C.cells i hi).centre (b.2 + unit _ b.1)) *
            (fieldAverage C.toScales 𝔫.cubeTest.hr i hi Z.base b.1 b.2 : GLN)⁻¹ ∈ G.complexified ∧
      ‖(((g ((C.cells i hi).centre b.2))⁻¹ * ((h𝒳.secondLink 𝔟 hL Z).data i b.1 b.2 : GLN) *
          g ((C.cells i hi).centre (b.2 + unit _ b.1)) *
            (fieldAverage C.toScales 𝔫.cubeTest.hr i hi Z.base b.1 b.2 : GLN)⁻¹ : GLN) : Mat) - 1‖ ≤
        8 * (K₅ * σ) := by
    obtain ⟨hb, hbY⟩ := mem_inter.1 hb
    have hbY' := Scales.mem_bondsWithin.1 (hSY hbY)
    obtain ⟨p, hp, hp₁, hp₂⟩ := key i hi b hb hbY
    obtain ⟨w, hw, hw₁, hw₂⟩ := hh _ hbY'.1
    obtain ⟨w', hw', hw₁', hw₂'⟩ := hh _ hbY'.2
    refine ⟨?_, quotient_mem_and_norm_sub_one_le hρ (hgG _) (hgG _) (Subtype.prop _) hw hw' hp
      (hw₁.trans hηK) (hw₁'.trans hηK) hp₁ (by rw [hp₂, ← hw₂, ← hw₂'])⟩
    rw [Data.toComplex_apply, Data.averages_apply_of_le _ _ hi]
    have hsub : C.bondCells hi b ⊆ 𝔖.X :=
      (bondCells_subset_of_outerSeqOn hb (hSY hbY)).trans (inter_subset_inter
        ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)
          (union_subset_union_left ℓ.linkSupport_subset_supportPlus))
    exact congrArg Subtype.val (fieldAverage_apply_congr_of_bondCells _ _ hi b fun μ x hx hx' ↦
      SupportField.extend_of_mem 1 (SupportField.restrict _ Z.base)
        (mem_bondsIn.2 ⟨hsub hx, hsub hx'⟩))
  refine (hmove (by positivity) hρ' (fun b hb ↦ ?_) fun b hb ↦ ?_).mono subset_rfl (by linarith)
  · obtain ⟨h₁, h₂, -⟩ := hquot b hb
    rw [Data.toComplex_apply, dite_eq_left hi, h₁]
    exact Subgroup.mem_sup_left h₂
  · obtain ⟨h₁, -, h₂⟩ := hquot b hb
    rw [Data.toComplex_apply, dite_eq_left hi, h₁]
    exact h₂

end Label.AreSmallOld

end CoreLean.WilsonLoop
