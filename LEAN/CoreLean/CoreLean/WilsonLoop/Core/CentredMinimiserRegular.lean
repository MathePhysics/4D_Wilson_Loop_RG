module

public import CoreLean.WilsonLoop.Core.CentredMinimiserReal
public import CoreLean.WilsonLoop.Core.CentredMinimiserMove
public import CoreLean.WilsonLoop.Core.ComplexMinimiserAverages
public import CoreLean.WilsonLoop.Core.PairLayerAverages

/-!
# A minimiser with small plaquettes is regular

Let the minimiser `U^{ax}(𝖣)` about a regular centre, at complex data `𝖣`, agree on its support with
a gauge field `F` whose plaquettes are small.  Its averages are its data, so these have values in
`G`, and they are regular since the plaquettes of `F` are small.  Hence `F` is the minimal
configuration for regular data, and it lies in `𝔘_W(B₃ε)` with the constant `ε` of the plaquettes.
In the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) this is the step from the bound of the
plaquettes of the second configuration at real data, in the proof of `lem:component-hypotheses`(ii),
to the regularity of its data and of itself.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.MinimiserUniquenessHyp.restrict_mem_regularFields_of_plaqDev_le`:
  the minimiser in the axial gauge is as regular as its plaquettes are small.

In the namespace `CoreLean.WilsonLoop.DomainSeq.IsRegularCentre`:
* `restrict_eq_axialMinimiser`: a gauge field which is the minimiser on the support;
* `exists_eq_averages_of_centredMinimiser_eq`: the averages are the data;
* `exists_regular_of_centredMinimiser_eq`: the averages and the field are regular.

## References

* Core, `thm:minimiser`(i), `prop:regular-averages`(ii), `def:chain-pair`(ii), the proofs of
  `prop:second-configuration` and `lem:component-hypotheses`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **A gauge field which is the minimiser on the support is the axial minimiser** (Core, the remark
after `def:chain-pair`): the statement of `exists_centredMinimiser_eq` for a gauge field `F` which
is on `W` the minimiser about the centre `Z`. -/
theorem IsRegularCentre.restrict_eq_axialMinimiser {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
    {W : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ} {Z : MinimiserCentre G S}
    (hZ : D.IsRegularCentre hr hG W a₀v a₁v Z) (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃)
    (hW : D.HasCollar W) {V : ComplexData N S} {V' : Data G S}
    (hVV' : ∀ i hi, ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi W →
      V i b.1 b.2 = V' i b.1 b.2)
    (hV' : IsRegularData hr D W V' a₁v) (hdef : D.IsCentredMinimiserDefined hG W a₀v Z V)
    {F : GField G S.size} (hF : EqOnBondsIn W (D.centredMinimiser hG W Z V) F.toConfig) :
    SupportField.restrict W F =
      axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V' := by
  obtain ⟨c, hc, hc'⟩ := hZ.exists_centredMinimiser_eq H hW hVV' hV' hdef
  rw [← hc']
  exact funext fun d ↦ Subtype.ext ((hF d d.2).symm.trans (congrFun₂ hc _ _))

/-- **The averages of a real minimiser with small plaquettes are its data** (Core,
`prop:regular-averages`(ii), `def:chain-pair`(ii)): there is `c > 0`, depending on `G`, `r_G` and
`L` only, such that for a regular centre `Z` with `a^v_0 ≤ c` and a small polydisc, `ρ ≤ c` and
`B₆ρ ≤ c`, a gauge field `F` which is on `W` the minimiser about `Z` at complex data `V`, with
`|F(∂p) - 1| ≤ α (a₀/a_i)²` for the plaquettes `p` in `W ∩ Ω_i`, `L²α ≤ c`, has the averages `V` on
the bonds of the layers in `W`. -/
theorem IsRegularCentre.exists_eq_averages_of_centredMinimiser_eq {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem}, C.L = L → 2 ≤ C.mT → ∀ {e : ℕ} {he : e ≤ C.mT} {R : ℕ}
      [NeZero R] {D : DomainSeq C.toScales e he R} {W : Finset (Site C.size)} {a₀v a₁v B₃ : ℝ},
      D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃ → D.HasCollar W → a₀v ≤ c →
      ∀ {n : ℕ}, D.Ω (n + 1) = ∅ → ∀ {Z : MinimiserCentre G C.toScales},
      D.IsRegularCentre hr hG W a₀v a₁v Z → 0 ≤ Z.bound → Z.radius ≤ c → Z.bound * Z.radius ≤ c →
      ∀ {V : ComplexData N C.toScales}, D.IsCentredMinimiserDefined hG W a₀v Z V →
      ∀ {F : GField G C.size}, EqOnBondsIn W (D.centredMinimiser hG W Z V) F.toConfig →
      ∀ {α : ℝ}, 0 ≤ α → (C.L : ℝ) ^ 2 * α ≤ c →
      (∀ i ≤ n, ∀ p ∈ plaquettesIn (W ∩ D.Ω i),
        (plaqDev F p : ℝ) ≤ α * (C.spacing 0 / C.spacing i) ^ 2) →
      ∀ i hi, ∀ b ∈ D.layerBonds i hi, b ∈ C.bondsWithin i hi W →
        V i b.1 b.2 = Data.averages hr F i b.1 b.2 := by
  obtain ⟨c₁, hc₁, hav⟩ := exists_complexAverages_minimiserAt_eq (G := G) hr hG L
  obtain ⟨c₂, hc₂, hreal⟩ := exists_complexAverages_eq_averages_of_mem_Ω (G := G) hr L
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro C hCL hmT e he R _ D W a₀v a₁v B₃ H hW ha₀ n hn Z hZ hB₆ hρ hBρ V hdef F hF α hα hαc hp i hi
    b hb hbW
  subst hCL
  simp only [le_min_iff] at ha₀ hρ hBρ hαc
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbW
  have hbc := H.containsLayerBlocks i hi b hb h₁ h₂
  rw [← hreal rfl H.two_mul_L_le (fun _ ↦ subset_rfl) hn hα (by linarith [hαc.2]) hp i hi b hb hbc,
    ← hav rfl hmT D H.two_mul_L_le W hW a₀v Z H.a₀v_nonneg ha₀.1 hB₆ hρ.1 hBρ.1 V hdef i hi b hb
      hbc,
    Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi]
  exact Scales.complexAverage_congr fun d hd ↦ hF d (bondsIn_mono hbc hd)

/-- **A minimiser in the axial gauge is as regular as its plaquettes are small** (Core,
`lem:two-minimisers`(i), `prop:regular-averages`(ii), `thm:minimiser`(i)): let a gauge field `F` be
on `W` the minimiser in the axial gauge for regular data `V`, with `|F(∂p) - 1| ≤ α (a₀/a_i)²` for
the plaquettes `p` in `W ∩ Ω_i`, where `2L²α ≤ a^v_1`.  Then `F ∈ 𝔘_W(2L²B₃α)`.  For the averages of
`F` are regular with `2L²α` (`DomainSeq.isRegularData_averages_of_mem_Ω`), and `F` is the minimiser
in the axial gauge for them. -/
theorem MinimiserUniquenessHyp.restrict_mem_regularFields_of_plaqDev_le {r : ℝ}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {C : CubeSystem} {e : ℕ} {he : e ≤ C.mT} {R : ℕ}
    [NeZero R] {D : DomainSeq C.toScales e he R} {W : Finset (Site C.size)} {a₀v a₁v B₃ : ℝ}
    (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (hW : D.HasCollar W)
    {𝔱 : TransportRule G C.toScales} {V : Data G C.toScales} (hV : IsRegularData hr D W V a₁v)
    {F : GField G C.size}
    (hF : SupportField.restrict W F = axialMinimiser hr D W hG 𝔱 a₀v a₁v V) {n : ℕ}
    (hn : D.Ω (n + 1) = ∅) {α : ℝ} (hα : 0 ≤ α)
    (hαc : (C.L : ℝ) ^ 2 * α ≤ regAvgSmallConst G r C.L) (hαa : 2 * ((C.L : ℝ) ^ 2 * α) ≤ a₁v)
    (hp : ∀ i ≤ n, ∀ p ∈ plaquettesIn (W ∩ D.Ω i),
      (plaqDev F p : ℝ) ≤ α * (C.spacing 0 / C.spacing i) ^ 2) :
    SupportField.restrict W F ∈ regularFields D W hG (B₃ * (2 * ((C.L : ℝ) ^ 2 * α))) := by
  have hreg := isRegularData_averages_of_mem_Ω hr H.two_mul_L_le (fun _ ↦ subset_rfl) hn
    subset_rfl hW hα hαc hp
  rw [H.restrict_eq_axialMinimiser_averages hW H hW subset_rfl (fun _ ↦ subset_rfl) hV hF
    (hreg.mono hαa)]
  exact H.axialMinimiser_mem_regularFields _ (by positivity) hαa hreg

/-- **A minimiser with small plaquettes is regular, and so are its data** (Core, the proof of
`lem:component-hypotheses`(ii); `prop:regular-averages`(ii), `thm:minimiser`(i)): there is `c > 0`,
depending on `G`, `r_G` and `L` only, with the following property.  Let `Z` be a regular centre on
`W` with `a^v_0 ≤ c` and a small polydisc, `ρ ≤ c` and `B₆ρ ≤ c`, and let the minimiser about `Z` be
defined at the complex data `V`.  If on `W` it is a gauge field `F` with
`|F(∂p) - 1| ≤ α (a₀/a_i)²` for the plaquettes `p` in `W ∩ Ω_i`, where `L²α ≤ c` and
`2L²α ≤ a^v_1`, then

* the averages of `F` are regular data on `W` with the constant `2L²α`;
* `V` has their values on the bonds of the layers in `W`;
* `F ∈ 𝔘_W(2L²B₃α)`. -/
theorem IsRegularCentre.exists_regular_of_centredMinimiser_eq {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem}, C.L = L → 2 ≤ C.mT → ∀ {e : ℕ} {he : e ≤ C.mT} {R : ℕ}
      [NeZero R] {D : DomainSeq C.toScales e he R} {W : Finset (Site C.size)} {a₀v a₁v B₃ : ℝ},
      D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃ → D.HasCollar W → a₀v ≤ c →
      ∀ {n : ℕ}, D.Ω (n + 1) = ∅ → ∀ {Z : MinimiserCentre G C.toScales},
      D.IsRegularCentre hr hG W a₀v a₁v Z → 0 ≤ Z.bound → Z.radius ≤ c → Z.bound * Z.radius ≤ c →
      ∀ {V : ComplexData N C.toScales}, D.IsCentredMinimiserDefined hG W a₀v Z V →
      ∀ {F : GField G C.size}, EqOnBondsIn W (D.centredMinimiser hG W Z V) F.toConfig →
      ∀ {α : ℝ}, 0 ≤ α → (C.L : ℝ) ^ 2 * α ≤ c → 2 * ((C.L : ℝ) ^ 2 * α) ≤ a₁v →
      (∀ i ≤ n, ∀ p ∈ plaquettesIn (W ∩ D.Ω i),
        (plaqDev F p : ℝ) ≤ α * (C.spacing 0 / C.spacing i) ^ 2) →
      IsRegularData hr D W (Data.averages hr F) (2 * ((C.L : ℝ) ^ 2 * α)) ∧
        (∀ i hi, ∀ b ∈ D.layerBonds i hi, b ∈ C.bondsWithin i hi W →
          V i b.1 b.2 = Data.averages hr F i b.1 b.2) ∧
        SupportField.restrict W F ∈ regularFields D W hG (B₃ * (2 * ((C.L : ℝ) ^ 2 * α))) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1, one_pos, fun {C} hC ↦ absurd C.L_pos (by omega)⟩
  obtain ⟨c₁, hc₁, hdata⟩ := IsRegularCentre.exists_eq_averages_of_centredMinimiser_eq hr hG L
  refine ⟨min c₁ (regAvgSmallConst G r L), lt_min hc₁ (regAvgSmallConst_pos G hr.pos hL), ?_⟩
  intro C hCL hmT e he R _ D W a₀v a₁v B₃ H hW ha₀ n hn Z hZ hB₆ hρ hBρ V hdef F hF α hα hαc hαa hp
  subst hCL
  simp only [le_min_iff] at ha₀ hρ hBρ hαc
  -- the averages of `F` are regular, and they are the data
  have hreg : IsRegularData hr D W (Data.averages hr F) (2 * ((C.L : ℝ) ^ 2 * α)) :=
    isRegularData_averages_of_mem_Ω hr H.two_mul_L_le (fun _ ↦ subset_rfl) hn subset_rfl hW hα
      hαc.2 hp
  have hV := hdata rfl hmT H hW ha₀.1 hn hZ hB₆ hρ.1 hBρ.1 hdef hF hα hαc.1 hp
  refine ⟨hreg, hV, ?_⟩
  -- so `F` is the minimal configuration for regular data
  exact H.restrict_mem_regularFields_of_plaqDev_le hW (hreg.mono hαa)
    (hZ.restrict_eq_axialMinimiser H hW hV (hreg.mono hαa) hdef hF) hn hα hαc.2 hαa hp

end CoreLean.WilsonLoop.DomainSeq
