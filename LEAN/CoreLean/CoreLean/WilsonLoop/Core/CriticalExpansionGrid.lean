module

public import CoreLean.WilsonLoop.Core.ExpansionFamilyGrid
public import CoreLean.WilsonLoop.Core.LandauBoundsOn

/-!
# A critical configuration about a regular base, on a grid — `lem:critical-expansion`

This file proves `lem:critical-expansion` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) for
upstream's sequences `SeqDom`, on a grid on which upstream's theorems hold.
`Core/CriticalExpansion.lean` states it for the sequences `DomainSeq` with the numbers of
`thm:minimiser`.

## Main definitions

* `CoreLean.RetainedVariational.HasExpansionAt`: the conclusion of the lemma for two configurations.

## Main statements

* `CoreLean.RetainedVariational.exists_criticalExpansion_onGrid`: the lemma.

## Implementation notes

* **The proof** is the Core's.  `lem:plaquette-fields` gives `thm:landau-gauge` for `U₀` and `U`: an
  admissible `u` and `A` in the Landau gauge with `eq:landau-bounds`.  The first two bounds say
  `‖A‖_{∞,*} ≤ B₂(C_pf α₀ + α₁)` (`landauFieldNorm_le_of_landauBoundsOn`).  `U^{u⁻¹}` is critical by
  `lem:problem-covariance`, so `A` is a Landau critical field of the data of `U`
  (`landauCriticalFieldOn_of_gauge`), and the uniqueness of `thm:critical`(ii) gives `A = 𝓗(𝔟_B)`.
* **The extension by `1`.**  Upstream's theorems are read at the extensions of the two fields by `1`
  off `𝒩`; the objects of the statement are the same there (`Core/ExpansionFamilyLocality.lean`).

## References

* Core, `lem:critical-expansion`, `thm:landau-gauge`, `lem:plaquette-fields`, `thm:critical`(ii),
  `lem:problem-covariance`, `thm:support`.
-/

@[expose] public section

open Filter Set

open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge WalkLocal
  BlockFormDirichlet SFBounds PairConcrete BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-- The conclusion of `thm:landau-gauge` on a support, transported along an equality of sequences:
the sequence reblocked to its own block size is the sequence
(`retainedBaseReblock_same`), not by definition. -/
theorem RetainedPlaquetteLandauSupportedAt.of_eq {hG : G.LieInput} {S T : SeqDom} (h : T = S)
    {ΩD : Set Torus[T]} {ΩD' : Set Torus[S]} {F W : Cfg[T]} {F' W' : Cfg[S]} {ε B₂ : ℝ}
    (hΩ : HEq ΩD ΩD') (hF : HEq F F') (hW : HEq W W')
    (H : RetainedPlaquetteLandauSupportedAt (S := T) hG ΩD F W ε B₂) :
    RetainedPlaquetteLandauSupportedAt (S := S) hG ΩD' F' W' ε B₂ := by
  subst h
  obtain rfl := eq_of_heq hΩ
  obtain rfl := eq_of_heq hF
  obtain rfl := eq_of_heq hW
  exact H

/-- **The conclusion of `lem:critical-expansion` for two configurations** (Core,
`eq:critical-expansion`), with the constant `M` of the bounds (in the lemma `B₂(C_pf α₀ + α₁)`):
there are an admissible gauge transformation `u` for `U₀` with values in `G`, trivial off the
support, and a form `A` with values in `𝔤` in the Landau gauge of `U₀` with the bounds
`eq:landau-bounds`, such that `A = 𝓗(𝔟_B)` is the value of the expansion field for the reference
data `V₀` at `B` and `U = (e^{ia₀A}U₀)^u`, on every bond of the fine lattice as in the Core. -/
def HasExpansionAt (S : SeqDom) (hG : G.LieInput) (ΩD : Set Torus[S]) (V₀ : LBond S → GLN)
    (U₀ U : Cfg[S]) (ρ a M : ℝ) (B : LBond S → Mat) : Prop :=
  ∃ (u : Site (SequenceAverages.N0 S) → GLN) (A : Forms[S]),
    (∀ x, u x ∈ G.carrier) ∧ (∀ x ∉ S.ef ⁻¹' ΩD, u x = 1) ∧
    RetainedGauge.Admissible S .mean U₀ u ∧ (∀ μ x, A μ x ∈ G.lie) ∧
    InLandauGauge S hG ΩD U₀ A ∧ LandauBoundsOn S ΩD U₀ M A ∧
    A = expansionFieldOn S hG ΩD V₀ U₀ ρ a B ∧
    U = (AverageHolo.moveC U₀ (aC S • A)).gauge u

/-- **The expansion on a reblocked sequence is one on the sequence**: nothing in it reads the block
size and the separation (Core, the first remark after `thm:minimiser`). -/
theorem HasExpansionAt.of_retainedBaseReblock {S : SeqDom} {hG : G.LieInput}
    {ΩD : Set (Tor (ellT S.L S.mT))} {V₀ : LBond S → GLN} {U₀ U : Cfg[S]} {ρ a M : ℝ}
    {B : LBond S → Mat} {m : ℕ} {hm : m ≤ S.mM} {hC : RetainedBaseCells S m}
    (h : HasExpansionAt (retainedBaseReblock S m hm hC) hG ΩD V₀ U₀ U ρ a M B) :
    HasExpansionAt S hG ΩD V₀ U₀ U ρ a M B := by
  obtain ⟨u, A, hu, hu₁, hadm, hA, hR, hb, hexp, hUu⟩ := h
  exact ⟨u, A, hu, hu₁, (admissible_retainedBaseReblock_iff S hm hC _ _ _).1 hadm, hA, hR,
    fun j hj μ x hx hx' ↦ hb j hj μ x hx hx',
    hexp.trans (congrFun (expansionFieldOn_retainedBaseReblock hm hC) B),
    hUu⟩

/-- **A critical configuration about a regular base, on a grid** (Core, `lem:critical-expansion`),
for upstream's sequences: on a grid on which `lem:plaquette-fields` and `thm:critical` hold there
are numbers `ϱ`, `c`, `a`, `B₂`, `C_pf` such that for every sequence with `RM ≥ ϱ`, every support
and every base `U₀` with the constant `α₀ ≤ c` on the neighbourhood `𝒩` of `lem:base-setting`(i),
and every `ρ ≤ c`: the expansion field exists on the polydisc `‖B‖_∞ ≤ ρ` in the ball of radius `a`
and is unique there; and every configuration `U`, regular with `α₀`, equal to `U₀` off the support,
critical, in the axial gauge of `U₀`, whose averages `V` differ from those of `U₀` by at most `α₁`,
with `B₂(C_pf α₀ + α₁) ≤ a`, has the expansion `HasExpansionAt` at the rows `B` with
`e^{iB}V₀ = V`. -/
theorem exists_criticalExpansion_onGrid (hG : G.LieInput) (hGc : IsClosed G.mats)
    {L m₁ R₁ : ℕ} {ϱF cBox BBox β : ℝ} (hL : 3 ≤ L)
    (hm₂ : 2 ≤ m₁) (hcBox : 0 < cBox) (hF : RetainedPlaquetteFieldsTheorem hG L m₁ R₁ ϱF cBox BBox)
    (hB : RetainedSupportedCriticalBackgroundOnGrid hG L m₁ R₁ β) :
    ∃ ϱ c a B₂ Cpf : ℝ, 0 < c ∧ 0 < a ∧ 0 ≤ B₂ ∧ 1 ≤ Cpf ∧ ∀ S : SeqDom, S.L = L → S.mM = m₁ →
      ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 2 * S.L ≤ S.R * S.L ^ S.mM → 10 * S.L ^ m₁ < S.L ^ S.mT →
      ∀ ΩD : Set Torus[S], S.IsWide ΩD → SupportCollar S (S.ef ⁻¹' ΩD) →
        (∃ C : Set Torus[S], C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧ ΩD = ⋃ x ∈ C, cell (sM S 0) x) →
      ∀ Z, RetainedBaseNeighbourhood S m₁ R₁ ΩD Z →
      ∀ (U₀ : Cfg[S]) (α₀ : ℝ), 0 < α₀ → α₀ ≤ c →
        (∀ μ x, SupportCont.BondOf Z μ x → U₀ μ x ∈ G.carrier) →
        RetainedBaseFieldBounds (S := S) hG Z U₀ α₀ → ∀ ρ, 0 ≤ ρ → ρ ≤ c →
        (∃ φ, IsExpansionFamilyOn S hG ΩD (layerData S U₀) U₀ ρ a φ) ∧
        IsExpansionUniqueOn S hG ΩD (layerData S U₀) U₀ ρ a ∧
        ∀ (U : Cfg[S]) (α₁ : ℝ), 0 ≤ α₁ → α₁ ≤ c → B₂ * (Cpf * α₀ + α₁) ≤ a →
          (∀ μ x, SupportCont.BondOf Z μ x → U μ x ∈ G.carrier) →
          RetainedBaseFieldBounds (S := S) hG Z U α₀ →
          (∀ μ x, ¬SupportCont.BondOf (S.ef ⁻¹' ΩD) μ x → U μ x = U₀ μ x) →
          SupportedRegularField S hG (S.ef ⁻¹' ΩD) (restrictSupport S (S.ef ⁻¹' ΩD) U) α₀ →
          SupportedCriticalField S hG (S.ef ⁻¹' ΩD) (restrictSupport S (S.ef ⁻¹' ΩD) U) →
          InAxialGauge S .mean U₀ U →
          (∀ c ∈ retainedLayerBonds S ΩD,
            ‖((layerData S U c * (layerData S U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁) →
          ∀ B ∈ rowPolydisc G (LBond S) ρ,
            retainedBackgroundMovedData (layerData S U₀) B = layerData S U →
            HasExpansionAt S hG ΩD (layerData S U₀) U₀ U ρ a (B₂ * (Cpf * α₀ + α₁)) B := by
  obtain ⟨c₅, B₂, a₄', B_H, C₆, a₅', B₅', hc₅, hB₂, -, -, -, -, -, hF⟩ := hF
  obtain ⟨ϱB, cB, a, hcB, ha, hfam⟩ := exists_isExpansionFamilyOn_onGrid hG hGc hL hm₂ hB
  obtain ⟨δ, hδ, hcov⟩ := exists_supportedCriticalField_gaugeSupportedConfig hG hGc hL
  set Cpf := retainedPlaquetteCoefficient L R₁ BBox with hCpf
  have hCpf1 : 1 ≤ Cpf := le_max_left _ _
  have hCpf0 : 0 ≤ Cpf := zero_le_one.trans hCpf1
  set b : ℝ := (20 * (L : ℝ) + 3 * R₁) * (L : ℝ) ^ m₁ * (L : ℝ) ^ 3 with hb
  have hb0 : 0 ≤ b := by positivity
  obtain ⟨c, hc, hsmall⟩ : ∃ c : ℝ, 0 < c ∧ ∀ α₀ α₁ : ℝ, 0 ≤ α₀ → α₀ ≤ c → 0 ≤ α₁ → α₁ ≤ c →
      α₀ ≤ cB ∧ α₀ ≤ δ ∧ b * α₀ ≤ cBox ∧ ((L : ℝ) ^ m₁ + 1) * (Cpf * α₀) + α₁ ≤ c₅ ∧ c ≤ cB := by
    have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), c < cB ∧ c < δ ∧ b * c < cBox ∧
        ((L : ℝ) ^ m₁ + 1) * (Cpf * c) + c < c₅ := by
      have hlt {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {b : ℝ} (hb : 0 < b) :
          ∀ᶠ c in 𝓝[>] (0 : ℝ), f c < b :=
        nhdsWithin_le_nhds (hf.continuousAt.eventually_lt continuousAt_const (by rwa [h0]))
      exact (hlt continuous_id rfl hcB).and <| (hlt continuous_id rfl hδ).and <|
        (hlt (by fun_prop) (by simp) hcBox).and (hlt (by fun_prop) (by simp) hc₅)
    obtain ⟨c, h, hc⟩ := (hev.and self_mem_nhdsWithin).exists
    refine ⟨c, hc, fun α₀ α₁ hα hαc hα₁ hα₁c ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨hαc.trans h1.le, hαc.trans h2.le, le_trans ?_ h3.le, le_trans ?_ h4.le, h1.le⟩ <;>
      gcongr
  refine ⟨max ϱB (max ϱF (6 * (L : ℝ) * R₁ * (L : ℝ) ^ m₁)), c, a, B₂, Cpf, hc, ha, hB₂, hCpf1,
    fun S hSL hSm hϱ hRM hT ΩD hΩ hW hcell Z hZ U₀ α₀ hα₀ hα₀c hU₀ hb₀ ρ hρ hρc ↦ ?_⟩
  subst hSm hSL
  have hm : 2 ≤ S.mM := hm₂
  set F := retainedBaseGaugeExtension (S := S) Z U₀ with hFdef
  obtain ⟨hex, huniq, hser⟩ :=
    hfam S rfl rfl ((le_max_left _ _).trans hϱ) hRM hT ΩD hΩ hW hcell Z hZ U₀ α₀ hα₀.le
      (hsmall α₀ 0 hα₀.le hα₀c le_rfl hc.le).1 hU₀ hb₀ ρ hρ
    (hρc.trans (hsmall α₀ 0 hα₀.le hα₀c le_rfl hc.le).2.2.2.2) F rfl
  have hnear : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → F i x = U₀ i x :=
    fun i x hx ↦ retainedBaseGaugeExtension_eq_of_mem_nearD hZ U₀ i hx
  have hVF : ∀ c ∈ retainedLayerBonds S ΩD, layerData S F c = layerData S U₀ c :=
    fun c hc ↦ layerData_retainedBaseGaugeExtension hZ hW hRM U₀ hc
  have hfam₀ : ∃ φ, IsExpansionFamilyOn S hG ΩD (layerData S U₀) U₀ ρ a φ :=
    hex.imp fun φ hφ ↦ hφ.congr_base hΩ hm hRM hnear hVF
  have huniq₀ : IsExpansionUniqueOn S hG ΩD (layerData S U₀) U₀ ρ a :=
    huniq.congr_base hΩ hm hRM hnear hVF
  refine ⟨hfam₀, huniq₀, fun U α₁ hα₁ hα₁c ha₁ hU hbU hoff hregU hcrit hax hdata B hBr hBV ↦ ?_⟩
  obtain ⟨-, hαδ, hαb, hα5, -⟩ := hsmall α₀ α₁ hα₀.le hα₀c hα₁ hα₁c
  set W := retainedBaseGaugeExtension (S := S) Z U with hWdef
  have hnearW : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → W i x = U i x :=
    fun i x hx ↦ retainedBaseGaugeExtension_eq_of_mem_nearD hZ U i hx
  have hVW : ∀ c ∈ retainedLayerBonds S ΩD, layerData S W c = layerData S U c :=
    fun c hc ↦ layerData_retainedBaseGaugeExtension hZ hW hRM U hc
  have hblock := agreesOnDeterminingBlock_retainedBaseGaugeExtension (S := S) (N := N) hZ hΩ
  -- the Landau gauge theorem at the extensions of the two fields
  have hLandau : RetainedPlaquetteLandauSupportedAt (S := S) hG ΩD F W (Cpf * α₀ + α₁) B₂ := by
    have hαCpf : α₀ ≤ Cpf * α₀ := le_mul_of_one_le_left hα₀.le hCpf1
    refine RetainedPlaquetteLandauSupportedAt.of_eq
      (retainedBaseReblock_same S rfl le_rfl (retained_base_cells le_rfl)) .rfl .rfl .rfl ?_
    refine ((hF S rfl le_rfl ((le_max_right _ _).trans hϱ) hT).2.2 ΩD Z hΩ hW hcell hZ U₀ α₀ hα₀ hαb
      hU₀ hb₀).2.1 U α₁ hα₁ hU (plaquette_base_bounds_mono hG Z U hαCpf hbU)
      (fun μ x _ hx ↦ hoff μ x hx) ?_ (fun c ↦ ?_) hα5
    · exact inAxialGauge_congr (hblock U₀) (hblock U) hax
    · change ‖((layerData S W c.val * (layerData S F c.val)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁
      rw [hVW c.val c.property, hVF c.val c.property]
      exact hdata c.val c.property
  obtain ⟨u, A, huG, hu1, huadm, hAlie, hA0, hgauge, hAL, hAb, hrel⟩ := hLandau
  have hAb' : LandauBoundsOn S ΩD F (B₂ * (Cpf * α₀ + α₁)) A := hAb
  -- the rows of the data at the extensions
  have hBF : retainedBackgroundMovedData (layerData S F) B = layerData S W := by
    funext c
    by_cases hc : c ∈ retainedLayerBonds S ΩD
    · rw [hVW c hc, ← hBV]
      simp only [retainedBackgroundMovedData, hVF c hc]
    · have h1 : layerData S U c = layerData S U₀ c := layerData_eq_of_eq_off hΩ hRM hoff hc
      have h2 : layerData S W c = layerData S F c := by
        refine layerData_eq_of_eq_off hΩ hRM (fun μ x hx ↦ ?_) hc
        simp only [hWdef, hFdef, retainedBaseGaugeExtension, hoff μ x hx]
      have h3 := congrFun hBV c
      rw [h1] at h3
      rw [h2]
      simp only [retainedBackgroundMovedData, mul_eq_right] at h3 ⊢
      exact h3
  have hcritA : LandauCriticalFieldOn S hG ΩD (layerData S F) F B A := by
    refine landauCriticalFieldOn_of_gauge (U := W) huG hAlie hA0 hgauge hAL (fun u hu ↦ ?_)
      fun c hc ↦ ?_
    · rw [restrictSupport_congr (U' := U) fun μ x hx ↦ hnearW μ x (mem_nearD_of_mem hx.1)]
      exact hcov rfl hRM hW hα₀.le hαδ hregU hcrit u hu
    · rw [hrel ⟨c, hc⟩, hser B hBr.2, hBF]
  have hnorm : landauFieldNorm F (fun _ ↦ 1) A ≤ a :=
    (landauFieldNorm_le_of_landauBoundsOn (mul_nonneg hB₂ (by positivity))
      (retained_plaquette_extension_gauge S Z U₀ hU₀) hΩ hcritA.piF1_eq hAb').trans ha₁
  have hcritA₀ : LandauCriticalFieldOn S hG ΩD (layerData S U₀) U₀ B A :=
    hcritA.congr_base hΩ hm hRM hnear hVF
  have hA : A = expansionFieldOn S hG ΩD (layerData S U₀) U₀ ρ a B := by
    have hfamA := isHoloFamilyOn_holoFamily hfam₀
    exact huniq₀ B hBr ⟨⟨hcritA₀.piF1_eq, hcritA₀.inLandauGauge⟩, hcritA₀,
        (landauFieldNorm_congr_of_nearD hnear hcritA.piF1_eq _).symm.trans_le hnorm⟩
      ⟨hfamA.complex B (rowPolydisc_subset_rowPolydiscC hBr), hfamA.real B hBr⟩
  refine ⟨u, A, huG, hu1, huadm.congr_base fun p hp μ x hx hx' ↦ (hblock U₀ p hp μ x hx hx').symm,
    hAlie, hcritA₀.inLandauGauge, hAb'.congr_base hnear hcritA.piF1_eq, hA, ?_⟩
  funext μ x
  by_cases hx : SupportCont.BondOf (S.ef ⁻¹' ΩD) μ x
  swap
  · -- off the support the fields agree, `A` vanishes, and `u = 1` as the bond does not meet `Ω₁`
    have hx₁ : (μ, x) ∉ supportInteriorBonds S := fun h ↦ hx (support_active_subset S hW h)
    have h₀ : u x = 1 := retained_admissible_eq_one_exterior F u huadm x
      fun h ↦ hx₁ (Or.inl (S.mem_toDomSeq_Ω.2 h))
    have h₁ : u (x + unit _ μ) = 1 := retained_admissible_eq_one_exterior F u huadm _
      fun h ↦ hx₁ (Or.inr (S.mem_toDomSeq_Ω.2 h))
    simp [Config.gauge, AverageHolo.moveC, h₀, h₁, hoff μ x hx,
      eq_zero_of_piF1_eq_of_not_bondOf hcritA.piF1_eq hx]
  have h1 := hgauge μ x hx
  rw [Config.gauge, hnearW μ x (mem_nearD_of_mem hx.1)] at h1
  have h2 : AverageHolo.moveC U₀ (aC S • A) μ x = AverageHolo.moveC F (aC S • A) μ x := by
    simp only [AverageHolo.moveC, hnear μ x (mem_nearD_of_mem hx.1)]
  rw [Config.gauge, h2, ← h1]
  group

end CoreLean.RetainedVariational
