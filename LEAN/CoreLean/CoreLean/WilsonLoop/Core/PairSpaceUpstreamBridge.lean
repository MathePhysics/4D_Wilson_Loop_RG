import CoreLean.RetainedPairSpace
import CoreLean.WilsonLoop.Core.CoverGridBox
import CoreLean.WilsonLoop.Core.SupportedConfigBridge
import CoreLean.WilsonLoop.GaugeGroup.Logarithm

/-!
# Upstream's representatives of the space of pairs as ours

The spaces of pairs `𝔘^c_j(X; α₀, α₁, γ₀)` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:pair-space`) have two formalisations.  Ours (`Core/PairSpace.lean`) is on a `Finset` `X` of
fine sites of a cube system, with the pairs `PairOn N X` on the bonds of `X` and the conditions
`IsPairSpaceConfigRep` (on the configuration of a pair) and `IsPairSpaceRep` (adding the second
entry).  Upstream's (`CoreLean/RetainedPairSpace.lean`) is on a set `X'` of the continuum torus
of a `SeqDom`, with the pairs `RetainedSmallField.PairOn S X'` on the fine bonds of `X'` and the
representatives `RetainedSmallField.PairSpaceRep`.  This file shows that, on the closed union of
the cells of `X` (`Scales.toTorus X`), the representatives of upstream are ours: the conditions
(i), (ii) and the plaquettes of (iii) of `def:pair-space` transfer, with the gauges of (i) taking
their values in `𝔤` once `e^{20 L M B_r α₀} - 1 ≤ r_G`.

## Main definitions

* `CoreLean.WilsonLoop.bondsInEquivOfEq`: the bonds of `X` are upstream's bonds of a set of fine
  sites equal to the transported `X`, such as the fine sites of a set `X'` of the torus.
* `CoreLean.WilsonLoop.pairOnEquiv`: the pairs on the bonds of `X` are upstream's pairs on `X'`.
* `CoreLean.WilsonLoop.SupportField.ofSupportedConfig`: a supported configuration of `X'` with
  values in `G` as a field on `X`.

## Main statements

* `CoreLean.GaugeGroup.IsLogRadius.mem_lie_of_expU_mem`: `e^{iA} ∈ G` and `e^{‖A‖} - 1 ≤ r_G`
  give `A ∈ 𝔤` (`lem:logarithm`(ii)).
* `CoreLean.WilsonLoop.pairConfig_eq_cast`, `CoreLean.WilsonLoop.supportedConfigValue_eq_cast`:
  the configurations of the pairs and of the real parts are upstream's, along the equality of
  the sizes.
* `CoreLean.RetainedSmallField.PairSpaceRep.hasGaugeOn_box`: the gauges of upstream's (i) are our
  `HasGaugeOn`, with values in `𝔤`.
* `CoreLean.RetainedSmallField.PairSpaceRep.isPairSpaceConfigRep`: upstream's representatives are
  ours; `CoreLean.WilsonLoop.exists_isPairSpaceConfigRep_of_mem_pairSpace`, the pairs of
  upstream's `pairSpace` (hence of `pairSpace₂`) have representatives of ours.

## Implementation notes

* **Upstream's `BoxGauge` does not ask `A ∈ 𝔤`**, which `def:regular-pairs`(ii) asks and our
  `HasGaugeOn` keeps.  It follows from `U^v = e^{i a₀ A}` with `U^v ∈ G`, when
  `a₀ ‖A‖ ≤ 20 L M B_r α₀` is small: `e^{20 L M B_r α₀} - 1 ≤ r_G`.
* **The second entry** is not transferred: upstream's `DivergenceFormsOn` does not ask the form `K`
  of `𝐉 = D^*_U K + D_U ψ + p` to be antisymmetric, which the Core's `2`-forms are
  (`def:local-divergence-form`), so upstream's condition (iii) on `𝐉` is weaker than ours
  (`HasDivergenceSize`).
* The boxes of upstream's (i) are the grid boxes `CoverGridBox` of cells of side
  `L^{m_M} L^j`, and their image is asked to lie in `X'` as a set of real points; ours are boxes of
  sites of the covering space (`CoverBox`) with `ofs 0` of their sites in `X`.  A real point of the
  box is within `a₀/2` of a fine site of the box in every coordinate, so it lies in the cell of
  that site (`Core/CoverGridBox.lean`).
* The lemmas on bonds take a set `W'` of fine sites with `W' = Site.cast h '' X` and are those of
  `Core/SupportedConfigBridge.lean` along that equality; upstream's sets `X'` of the torus enter
  with `W' = fineSet S' X'` (`DomainSeq.ef_preimage_toTorus`).

## References

* Core, `def:pair-space`, `eq:pair-space-real`, `def:regular-pairs`(ii), `lem:logarithm`(ii),
  `def:local-divergence-form`.
-/

open Set Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Exponents in `𝔤` -/

namespace GaugeGroup.IsLogRadius

variable {G : GaugeGroup N} {r : ℝ}

/-- **An exponent of an element of `G` near `1` lies in `𝔤`** (Core, `lem:logarithm`(ii)): if
`e^{iA} ∈ G` and `e^{‖A‖} - 1 ≤ r_G`, then `A ∈ 𝔤`.  Indeed `‖e^{iA} - 1‖ ≤ e^{‖A‖} - 1 ≤ r_G < 1`,
so `‖A‖ < log 2` and `A = (1/i) log e^{iA}`, which lies in `𝔤`.

This belongs in `GaugeGroup/Logarithm.lean`, next to `IsLogRadius.smul_logM_mem_lie`; it is
here because that module has 478 downstream modules. -/
theorem mem_lie_of_expU_mem (hr : G.IsLogRadius r) {A : Mat} (hA : expU (I • A) ∈ G.carrier)
    (h : Real.exp ‖A‖ - 1 ≤ r) : A ∈ G.lie := by
  have hIA : ‖I • A‖ = ‖A‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hlt : ‖I • A‖ < Real.log 2 := by
    rw [hIA, Real.lt_log_iff_exp_lt two_pos]
    linarith [hr.lt_one]
  have h₁ : ‖((expU (I • A) : GLN) : Mat) - 1‖ ≤ r :=
    calc ‖((expU (I • A) : GLN) : Mat) - 1‖ = ‖NormedSpace.exp (I • A) - 1‖ := rfl
      _ ≤ Real.exp ‖I • A‖ - 1 := BakerCampbellHausdorff.norm_exp_sub_one_le ℂ _
      _ ≤ r := by rwa [hIA]
  have hmem := hr.smul_logM_mem_lie hA h₁
  have hlog : LogM ((expU (I • A) : GLN) : Mat) = I • A := LogM_exp hlt
  rwa [hlog, smul_smul, one_div, inv_mul_cancel₀ I_ne_zero, one_smul] at hmem

end GaugeGroup.IsLogRadius

namespace WilsonLoop

open Lattices LatticePaths SupportCont SequenceOperators RetainedGauge RetainedVariational
  RetainedSmallField

/-! ### The bonds, the configurations and the forms of a set and of its cells -/

section Bonds

/-! The lemmas of `SupportedConfigBridge` are stated for the support `Site.cast h '' D` itself.
Upstream's sets of the torus reach the bonds through their fine sites, which are that support only
up to an equality of sets (`DomainSeq.ef_preimage_toTorus`). The statements below take a set `W'`
of fine sites with `hW : W' = Site.cast h '' X`, and are proved by substituting `hW` into the
lemmas of `SupportedConfigBridge`. -/

variable [NeZero n] {S' : SeqDom} {h : n = SequenceAverages.N0 S'} {X : Finset (Site n)}
  {W' : Set (Site (SequenceAverages.N0 S'))} (hW : W' = Site.cast h '' (X : Set (Site n)))

include hW in
/-- `cast_mem_supportBondSet` for a set equal to the transported `X`. -/
theorem cast_mem_supportBondSet_of_eq {μ : Fin 4} {x : Site n} :
    (μ, x.cast h) ∈ supportBondSet S' W' ↔ (μ, x) ∈ bondsIn X := by
  subst hW
  exact cast_mem_supportBondSet S' h X

include hW in
/-- **The bonds of `X` are upstream's bonds of a set equal to the transported `X`**:
`bondsInEquiv` followed by the equality of the sets. With `W' = fineSet S' X'`, these are the
bonds `XBonds S' X'` of a set `X'` of the torus. -/
def bondsInEquivOfEq : bondsIn X ≃ supportBondSet S' W' :=
  (bondsInEquiv S' h X).trans (Equiv.subtypeEquivRight fun _ ↦ by rw [hW])

@[simp]
theorem coe_bondsInEquivOfEq_apply (b : bondsIn X) :
    (bondsInEquivOfEq hW b : Fin 4 × Site (SequenceAverages.N0 S')) = (b.1.1, b.1.2.cast h) :=
  rfl

/-- A function on upstream's bonds of `W'`, continued by `d` and read at a transported site, is the
function on the bonds of `X`, continued by `d`. Upstream's `supportedConfigValue` (continuation by
`1`) and `formValue` (continuation by `0`) are of this form. -/
theorem dite_mem_supportBondSet_cast {β : Sort*} (f : supportBondSet S' W' → β) (d : β)
    (μ : Fin 4) (x : Site n) {_ : Decidable ((μ, x.cast h) ∈ supportBondSet S' W')}
    [Decidable ((μ, x) ∈ bondsIn X)] :
    (if hb : (μ, x.cast h) ∈ supportBondSet S' W' then f ⟨_, hb⟩ else d) =
      if hb : (μ, x) ∈ bondsIn X then f (bondsInEquivOfEq hW ⟨(μ, x), hb⟩) else d :=
  dite_congr (propext (cast_mem_supportBondSet_of_eq hW)) (fun _ ↦ rfl) fun _ ↦ rfl

/-- The extension by `1` of a supported configuration of `W'` at a transported site. -/
theorem supportedConfigValue_apply_cast (V : SupportedConfig S' W' N) (μ : Fin 4) (x : Site n) :
    supportedConfigValue S' W' V μ (x.cast h) =
      if hb : (μ, x) ∈ bondsIn X then V (bondsInEquivOfEq hW ⟨(μ, x), hb⟩) else 1 :=
  dite_mem_supportBondSet_cast hW V 1 μ x

variable {G : GaugeGroup N}

include hW in
/-- **A supported configuration of `W'` with values in `G` as a field on `X`**: the inverse of
`SupportField.equivSupported`, along the equality of the sets. -/
def SupportField.ofSupportedConfig (V : SupportedConfig S' W' N) (hV : ∀ b, V b ∈ G.carrier) :
    SupportField G X :=
  (equivSupported S' h).symm ⟨V ∘ Equiv.subtypeEquivRight (fun _ ↦ by rw [hW]), fun _ ↦ hV _⟩

/-- **The extension by `1` of a supported configuration is that of its field**, along `h`:
`SupportField.supportedConfigValue_toSupported` along the equality of the sets. -/
theorem supportedConfigValue_eq_cast (V : SupportedConfig S' W' N) (hV : ∀ b, V b ∈ G.carrier) :
    supportedConfigValue S' W' V =
      ((SupportField.ofSupportedConfig hW V hV).extend 1).toConfig.cast h := by
  subst hW
  rw [← SupportField.supportedConfigValue_toSupported, ← SupportField.coe_equivSupported_apply,
    SupportField.ofSupportedConfig, Equiv.apply_symm_apply]
  rfl

end Bonds

section FineSet

variable [NeZero n] {S' : SeqDom} {h : n = SequenceAverages.N0 S'} {X : Finset (Site n)}
  {X' : Set (Tor (ellT S'.L S'.mT))} (hX : fineSet S' X' = Site.cast h '' (X : Set (Site n)))

/-- The extension by `0` of a form on the bonds of `X'` at a transported site. -/
theorem formValue_apply_cast (J : XBonds S' X' → Mat) (μ : Fin 4) (x : Site n) :
    formValue S' X' J μ (x.cast h) =
      if hb : (μ, x) ∈ bondsIn X then J (bondsInEquivOfEq hX ⟨(μ, x), hb⟩) else 0 :=
  dite_mem_supportBondSet_cast hX J 0 μ x

include hX in
/-- **The pairs on the bonds of `X` are upstream's pairs on the bonds of `X'`.** -/
def pairOnEquiv : PairOn N X ≃ RetainedSmallField.PairOn (N := N) S' X' where
  toFun q := (fun b ↦ q.U ((bondsInEquivOfEq hX).symm b),
    fun b ↦ q.J ((bondsInEquivOfEq hX).symm b))
  invFun q := ⟨fun b ↦ q.1 (bondsInEquivOfEq hX b), fun b ↦ q.2 (bondsInEquivOfEq hX b)⟩
  left_inv q := by simp
  right_inv q := by simp

@[simp]
theorem pairOnEquiv_apply_fst (q : PairOn N X) (b : XBonds S' X') :
    (pairOnEquiv hX q).1 b = q.U ((bondsInEquivOfEq hX).symm b) :=
  rfl

@[simp]
theorem pairOnEquiv_apply_snd (q : PairOn N X) (b : XBonds S' X') :
    (pairOnEquiv hX q).2 b = q.J ((bondsInEquivOfEq hX).symm b) :=
  rfl

@[simp]
theorem pairOnEquiv_symm_U (q : RetainedSmallField.PairOn (N := N) S' X') (b : bondsIn X) :
    ((pairOnEquiv hX).symm q).U b = q.1 (bondsInEquivOfEq hX b) :=
  rfl

@[simp]
theorem pairOnEquiv_symm_J (q : RetainedSmallField.PairOn (N := N) S' X') (b : bondsIn X) :
    ((pairOnEquiv hX).symm q).J b = q.2 (bondsInEquivOfEq hX b) :=
  rfl

/-- **The configuration of a pair is upstream's**, along `h`. -/
theorem pairConfig_eq_cast (q : RetainedSmallField.PairOn (N := N) S' X') :
    pairConfig S' q = ((pairOnEquiv hX).symm q).toConfig.cast h := by
  funext μ y
  rw [← Site.cast_cast_symm h y, Config.cast_apply_cast, pairConfig,
    supportedConfigValue_apply_cast hX]
  rfl

/-- A form on the bonds of `X'`, extended by `0` and read back along `h`, at a bond of `X`. -/
theorem formValue_cast_symm_apply (J : XBonds S' X' → Mat) {b : Fin 4 × Site n}
    (hb : b ∈ bondsIn X) :
    Form1.cast h.symm (formValue S' X' J) b.1 b.2 = J (bondsInEquivOfEq hX ⟨b, hb⟩) := by
  have := formValue_apply_cast hX J b.1 b.2
  rw [dite_eq_left hb] at this
  rw [Form1.cast_apply_eq]
  exact this

omit [NeZero n] in
include hX in
/-- The corners of a transported plaquette lie in the fine sites of `X'` if and only if the
corners of the plaquette lie in `X`. -/
theorem plaqIn_fineSet_cast_iff {μ ν : Fin 4} {x : Site n} :
    PlaqIn (fineSet S' X') μ ν (x.cast h) ↔ plaqCorners x μ ν ⊆ X := by
  rw [hX, plaqIn_image_cast, plaqIn_coe_iff]

end FineSet

/-- The forward difference of transported forms along a transported configuration is the
transported difference.

This belongs in `Lattice/ConfigCast.lean`, next to `plaq_cast`; it is here because that module
has 545 downstream modules. -/
theorem Dfw_cast {n' : ℕ} (h : n = n') (a : ℂ) (U : Config N n) (A : Form1 N n) (μ ν : Fin 4)
    (x : Site n) : Dfw a (U.cast h) μ (Form1.cast h A ν) (x.cast h) = Dfw a U μ (A ν) x := by
  subst h
  rfl

/-! ### Upstream's representatives on the closed union of the cells of a set -/

section Rep

variable [NeZero N] {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq C.toScales C.eM he R} {G : GaugeGroup N} {hG : G.LieInput}
  {Q : PairSetting hG D.toSeqDom} {j : ℕ} {X : Finset (Site C.size)} {α₀ α₁ γ₀ : ℝ}
  {q : RetainedSmallField.PairOn (N := N) D.toSeqDom (C.toTorus X)}
  {U : SupportedConfig D.toSeqDom (fineSet D.toSeqDom (C.toTorus X)) N}
  {A' : XBonds D.toSeqDom (C.toTorus X) → Matrix (Fin N) (Fin N) ℂ}

variable (C) in
/-- **The gauges of upstream's condition (i) are ours** (Core, `def:pair-space`(i),
`eq:pair-space-real`): a box of the covering space which is a union of cubes of `π_j`, with sides
of at most `20 L M a_j` and with its sites in `X`, has the gauge of upstream's representative,
continued by `1` off the box.  The gauge `A` takes its values in `𝔤` when
`e^{20 L M B_r α₀} - 1 ≤ r_G` (`GaugeGroup.IsLogRadius.mem_lie_of_expU_mem`): upstream's
`BoxGauge` does not ask it. -/
theorem _root_.CoreLean.RetainedSmallField.PairSpaceRep.hasGaugeOn_box
    (hrep : PairSpaceRep Q j (C.toTorus X) α₀ α₁ γ₀ q U A') {r : ℝ} (hr : G.IsLogRadius r)
    (hα : Real.exp (20 * C.L * C.M * Q.Br * α₀) - 1 ≤ r) {B : CoverBox}
    (hB : B.IsUnionOfCubes (C.L ^ (C.eM + j))) (hside : B.side ≤ 20 * C.L * C.M * C.L ^ j)
    (hBX : ∀ z ∈ B.sites, ofs 0 z ∈ X) :
    HasGaugeOn G (C.spacing 0)
      ((SupportField.ofSupportedConfig (D.ef_preimage_toTorus X) U
        hrep.real_mem).extend 1).toConfig B.sites (C.spacing j)
      (B.side * C.spacing 0 / C.spacing j * Q.Br * α₀) := by
  classical
  set σ := C.L ^ (C.eM + j) with hσ
  have hσpos : 0 < σ := pow_pos C.L_pos _
  by_cases hpos : ∀ ν, 0 < B.len ν / σ
  swap
  · -- a side without cells: the box has no sites
    push Not at hpos
    obtain ⟨ν, hν⟩ := hpos
    have hlen : B.len ν = 0 := by
      obtain ⟨c, hc⟩ := (hB ν).2
      rw [hc, Nat.mul_div_cancel_left _ hσpos] at hν
      rw [hc, Nat.le_zero.1 hν, mul_zero]
    have hempty : ∀ z, z ∉ B.sites := fun z hz ↦ by
      have := hz ν
      rw [hlen, Nat.cast_zero, add_zero] at this
      omega
    exact ⟨fun _ ↦ 1, fun _ _ ↦ 0, fun _ z hz ↦ absurd hz (hempty z),
      fun _ _ z hz ↦ absurd hz (hempty z)⟩
  have hσodd : Odd σ := C.odd_L.pow
  have hside_eq := CoverBox.side_eq_mul_sup_cells hB hpos
  set Bg := B.toGridBox σ hpos
  have hsites : Bg.fineSites σ 0 = B.sites := CoverBox.fineSites_toGridBox hσodd hB hpos
  have hwidth : boxWidth D.toSeqDom j = σ := (pow_add _ _ _).symm
  have hbox : PairBox D.toSeqDom (C.toTorus X) j Bg := by
    refine ⟨fun μ ↦ Nat.le_of_mul_le_mul_left ?_ hσpos, fun z hz ↦ ?_⟩
    · calc σ * Bg.cells μ = B.len μ := Nat.mul_div_cancel' (hB μ).2
        _ ≤ 20 * C.L * C.M * C.L ^ j := (B.len_le_side μ).trans hside
        _ = σ * (20 * C.L) := by rw [hσ, pow_add, CubeSystem.M]; ring
    · rw [hwidth] at hz
      exact C.coe_mem_toTorus_of_mem_coverBox hσodd (fun y hy ↦ hBX y (hsites ▸ hy)) hz
  obtain ⟨v, A, hv, heq, hA, hgrad⟩ := hrep.real_boxes Bg hbox
  simp only [hwidth, hsites, D.a0_toSeqDom, D.sp_toSeqDom,
    supportedConfigValue_eq_cast (D.ef_preimage_toTorus X) U hrep.real_mem,
    reduceCover_eq_cast_ofs D.size_eq_N0, Config.cast_apply_cast] at hv heq hA hgrad
  set V := (SupportField.ofSupportedConfig (D.ef_preimage_toTorus X) U
    hrep.real_mem).extend 1
  -- `a_j = L^j a₀`
  have hsp : C.spacing j = (C.L : ℝ) ^ j * C.spacing 0 := by
    rw [← C.sp_eq_spacing, ← C.eta_eq_spacing_zero, sp]
  have hK : boxSide D.toSeqDom j Bg / C.spacing j * Q.Br * α₀ =
      B.side * C.spacing 0 / C.spacing j * Q.Br * α₀ := by
    have hσR : (σ : ℝ) = (C.L : ℝ) ^ C.eM * (C.L : ℝ) ^ j := by rw [hσ, pow_add]; push_cast; rfl
    have hM : ((D.toSeqDom.L ^ D.toSeqDom.mM : ℕ) : ℝ) = (C.L : ℝ) ^ C.eM := by push_cast; rfl
    rw [boxSide, gridSide, D.sp_toSeqDom, hside_eq, Nat.cast_mul, hσR, hM, hsp]
    field_simp
  simp only [hK] at hA hgrad
  refine ⟨fun z ↦ if hz : z ∈ B.sites then ⟨v z, hv z hz⟩ else 1, A,
    fun μ z hz hz' ↦ ?_, fun μ ν z h₀ h₁ h₂ h₃ ↦ hgrad μ ν z h₀ h₂ h₁ h₃⟩
  have hE := heq μ z hz hz'
  have hAz := hA μ z hz hz'
  beta_reduce
  rw [dite_eq_left hz, dite_eq_left hz']
  refine ⟨?_, hE.trans (by rw [smul_smul]), hAz⟩
  -- the gauge `A` takes its values in `𝔤`
  have ha₀ := C.spacing_pos 0
  have haj := C.spacing_pos j
  have hmem : expU (I • ((C.spacing 0 : ℂ) • A μ z)) ∈ G.carrier := by
    rw [← hE]
    exact G.carrier.mul_mem (G.carrier.mul_mem (hv z hz) (V μ (ofs 0 z)).2)
      (G.carrier.inv_mem (hv _ hz'))
  have hside' : (B.side : ℝ) ≤ 20 * C.L * C.M * C.L ^ j := by exact_mod_cast hside
  have hside₀ : (0 : ℝ) < B.side := by
    have := (Nat.div_pos_iff.1 (hpos 0)).2.trans (B.len_le_side 0)
    exact_mod_cast hσpos.trans_le this
  have hratio : (C.L : ℝ) ^ j * C.spacing 0 / C.spacing j = 1 := by
    rw [← hsp, div_self haj.ne']
  have hP : 0 ≤ Q.Br * α₀ := by
    by_contra hneg
    have : 0 < B.side * C.spacing 0 / C.spacing j := by positivity
    nlinarith [norm_nonneg (A μ z)]
  have hsmall : C.spacing 0 * ‖A μ z‖ ≤ 20 * C.L * C.M * Q.Br * α₀ :=
    calc C.spacing 0 * ‖A μ z‖ ≤ C.spacing j * ‖A μ z‖ :=
          mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le j)) (norm_nonneg _)
      _ ≤ B.side * C.spacing 0 / C.spacing j * (Q.Br * α₀) := by rw [← mul_assoc]; exact hAz
      _ ≤ 20 * C.L * C.M * C.L ^ j * C.spacing 0 / C.spacing j * (Q.Br * α₀) := by gcongr
      _ = 20 * C.L * C.M * Q.Br * α₀ := by
          rw [mul_div_assoc, mul_assoc _ ((C.L : ℝ) ^ j), ← mul_div_assoc, hratio]
          ring
  have hnorm : ‖(C.spacing 0 : ℂ) • A μ z‖ = C.spacing 0 * ‖A μ z‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha₀.le]
  have hexp : Real.exp ‖(C.spacing 0 : ℂ) • A μ z‖ - 1 ≤ r := by
    have := Real.exp_le_exp.2 (hnorm.trans_le hsmall)
    linarith
  have hlie := G.smul_mem_lie (hr.mem_lie_of_expU_mem hmem hexp) (C.spacing 0)⁻¹
  rwa [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ha₀.ne', Complex.ofReal_one,
    one_smul] at hlie

variable (C) in
/-- **Upstream's representatives of `𝔘^c_j` are ours** (Core, `def:pair-space`(i), (ii) and the
plaquettes of (iii)): on the closed union of the cells of a set `X` of fine sites, the pair, the
real part and the form `A'` of a representative of upstream's `def:pair-space`, read on the bonds
of `X`, satisfy the conditions of `def:pair-space` on the configuration of the pair, when
`e^{20 L M B_r α₀} - 1 ≤ r_G` (for the values of the gauges in `𝔤`,
`PairSpaceRep.hasGaugeOn_box`). -/
theorem _root_.CoreLean.RetainedSmallField.PairSpaceRep.isPairSpaceConfigRep
    (hrep : PairSpaceRep Q j (C.toTorus X) α₀ α₁ γ₀ q U A') {r : ℝ} (hr : G.IsLogRadius r)
    (hα : Real.exp (20 * C.L * C.M * Q.Br * α₀) - 1 ≤ r) :
    IsPairSpaceConfigRep C G Q.Br j α₀ α₁
      ((pairOnEquiv (D.ef_preimage_toTorus X)).symm q)
      (SupportField.ofSupportedConfig (D.ef_preimage_toTorus X) U
        hrep.real_mem)
      (Form1.cast D.size_eq_N0.symm (formValue D.toSeqDom (C.toTorus X) A')) where
  eq b := by
    refine (hrep.rep _).trans ?_
    rw [formValue_cast_symm_apply (D.ef_preimage_toTorus X) A' b.2, PairConcrete.aC,
      D.a0_toSeqDom]
    rfl
  plaq_le p hp := by
    obtain ⟨hlt, hsub⟩ := mem_plaquettesIn.1 hp
    have := hrep.real_plaq p.2.1 p.2.2 (p.1.cast D.size_eq_N0) hlt.ne
      ((plaqIn_fineSet_cast_iff (D.ef_preimage_toTorus X)).2 hsub)
    rwa [supportedConfigValue_eq_cast (D.ef_preimage_toTorus X) U hrep.real_mem, plaq_cast,
      D.a0_toSeqDom, D.sp_toSeqDom] at this
  box _ hB hside hBX := hrep.hasGaugeOn_box C hr hα hB hside hBX
  form_mem b hb := by
    rw [formValue_cast_symm_apply (D.ef_preimage_toTorus X) A' hb]
    exact hrep.form_mem _
  form_le b hb := by
    have hmem : b.2.cast D.size_eq_N0 ∈ bondsOf (fineSet D.toSeqDom (C.toTorus X)) b.1 :=
      (cast_mem_supportBondSet_of_eq (D.ef_preimage_toTorus X)).2 hb
    have hle : ‖formValue D.toSeqDom (C.toTorus X) A' b.1 (b.2.cast D.size_eq_N0)‖ ≤
        sup1On D.toSeqDom (C.toTorus X) (formValue D.toSeqDom (C.toTorus X) A') :=
      le_supOn (a := (b.1, b.2.cast D.size_eq_N0)) hmem
    have hform := hrep.form_sup
    rw [D.sp_toSeqDom] at hform
    rw [Form1.cast_apply_eq]
    exact (mul_le_mul_of_nonneg_left hle (C.spacing_pos j).le).trans hform
  grad_le x μ ν hx := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      (by rw [← D.sp_toSeqDom j]; exact hrep.form_grad)
    have hF : formValue D.toSeqDom (C.toTorus X) A' =
        Form1.cast D.size_eq_N0 (Form1.cast D.size_eq_N0.symm (formValue _ _ A')) := by
      rw [Form1.cast_cast, Form1.cast_rfl]
    refine le_of_eq_of_le ?_ (le_supOn (a := (μ, ν, x.cast D.size_eq_N0))
      ((plaqIn_fineSet_cast_iff (D.ef_preimage_toTorus X)).2 hx))
    rw [supportedConfigValue_eq_cast (D.ef_preimage_toTorus X) U hrep.real_mem,
      PairConcrete.aC, D.a0_toSeqDom]
    conv_rhs => rw [hF]
    exact congrArg norm (Dfw_cast D.size_eq_N0 _ _ _ μ ν x).symm
  plaq_pair_le p hp := by
    obtain ⟨hlt, hsub⟩ := mem_plaquettesIn.1 hp
    have := hrep.plaq_bound p.2.1 p.2.2 (p.1.cast D.size_eq_N0) hlt.ne
      ((plaqIn_fineSet_cast_iff (D.ef_preimage_toTorus X)).2 hsub)
    rwa [pairConfig_eq_cast (D.ef_preimage_toTorus X), plaq_cast, D.a0_toSeqDom,
      D.sp_toSeqDom] at this

variable (C) in
/-- **The pairs of upstream's `𝔘^c_j` are pairs with the conditions of `def:pair-space` on their
configuration**, on the closed union of the cells of a set `X` of fine sites, when
`e^{20 L M B_r α₀} - 1 ≤ r_G` (`PairSpaceRep.isPairSpaceConfigRep`); in particular those of
`𝔘^c_j(X; α₀, α₁) = pairSpace₂`. -/
theorem exists_isPairSpaceConfigRep_of_mem_pairSpace
    (hq : q ∈ RetainedSmallField.pairSpace Q j (C.toTorus X) α₀ α₁ γ₀) {r : ℝ}
    (hr : G.IsLogRadius r) (hα : Real.exp (20 * C.L * C.M * Q.Br * α₀) - 1 ≤ r) :
    ∃ (U : SupportField G X) (A'' : Form1 N C.size), IsPairSpaceConfigRep C G Q.Br j α₀ α₁
      ((pairOnEquiv (D.ef_preimage_toTorus X)).symm q) U A'' :=
  let ⟨_, _, hrep⟩ := hq
  ⟨_, _, hrep.isPairSpaceConfigRep C hr hα⟩

end Rep

end WilsonLoop

end CoreLean
