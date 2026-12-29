module

public import CoreLean.WilsonLoop.Core.CriticalExpansion
public import CoreLean.WilsonLoop.Core.MinimiserRegime
public import CoreLean.WilsonLoop.Core.SupportBackgroundReblock
public import CoreLean.WilsonLoop.Core.SupportLandauChartExists
public import CoreLean.WilsonLoop.Core.SupportMovedBase

/-!
# The moved minimiser on a support

`lem:support-moved-minimiser` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) for the
sequences of domains of this folder: there are numbers `K` of `thm:minimiser` and `Kd` of
`thm:background-field` at which `HasSupportMovedMinimiser` holds.

## Main statements

* `CoreLean.WilsonLoop.exists_isSupportBackgroundBase`: every continuation of a minimal
  configuration on a support is a base of the background field, on a polydisc whose radius depends
  on the cutoff `a^v_0` only.
* `CoreLean.WilsonLoop.MinimiserConstants.eventually_hasSupportMovedMinimiser`:
  `HasSupportMovedMinimiser` holds in the regime of `thm:minimiser`, for all `Kd` with a large
  constant `B₆` and then a large `C'_d`.
* `CoreLean.WilsonLoop.MinimiserConstants.eventually_hasSupportBackgroundField`: so does
  `HasSupportBackgroundField` (`thm:background-field` on the supports), for the same `Kd`.
* `CoreLean.WilsonLoop.MinimiserConstants.eventually_exists_hasSupportMovedMinimiser`: there are
  such `Kd`, for every `C_d ≥ 1`.

## Implementation notes

**The numbers.**  The Core makes `a^v_1` smaller "if necessary", so that data with
`C'_d ε ≤ a^v_1` are regular enough.  In `MinimiserConstants` the number `a^v_1` belongs to
`thm:minimiser`, whose regime bounds `a^v_0` only.  We make `C'_d` larger instead, once the numbers
`K` are chosen; the Core asks of it only `C'_d ≥ 1 + 4C_d`.

**The block size.**  Upstream's theorem on a support asks for blocks which are larger than the grid
of its operators by a factor `L R₂`.  We apply it to the sequence reblocked to a fixed block size
`L^{e₁}`; the background field does not depend on the block size.

## References

* Core, `lem:support-moved-minimiser`, `eq:support-moved-bounds`, `thm:background-field`(ii), (iii),
  `thm:support`, `thm:minimiser`.
-/

@[expose] public section

open Filter Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex PairConcrete WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}

/-- **A continuation is a base of the background field, from the chart of the moved minimiser**
(Core, `lem:support-moved-minimiser`, `thm:background-field`(ii), (iii)): given the chart at the
continuation of the configuration by `1`, with the constants `C` and `a₅`, on a polydisc whose
radius is small against `a₅` and with a constant `B₆ ≥ 50 C`. -/
theorem isSupportBackgroundBase_of_isSupportLandauChart {hG : G.LieInput}
    {W : Finset (Site S.size)} {Ω : Set (Tor (Lattices.ellT S.L S.mT))} {hΩ}
    {V₀ : Data G S} {U : GField G S.size} {F F₀} {r' a C a₅ ρ B₆ : ℝ}
    (h : IsSupportLandauChart D.toSeqDom hG (S.toTorus W) Ω hΩ (V₀.toLayer D)
      (supportedConfigValue D.toSeqDom (D.toSeqDom.ef ⁻¹' S.toTorus W)
        (restrictSupport D.toSeqDom (D.toSeqDom.ef ⁻¹' S.toTorus W)
          (U.toConfig.cast D.size_eq_N0))) F F₀ r' a C a₅)
    (hρ : ρ < r') (hB₆ : 50 * C ≤ B₆) (hs : (50 * B₆ + 2 * C) * ρ ≤ a₅) :
    D.IsSupportBackgroundBase hG W a V₀ U ρ B₆ := by
  set U' := U.toConfig.cast D.size_eq_N0 with hU'
  have hC := h.nonneg
  have hB₀ : 0 ≤ B₆ := (by positivity : 0 ≤ 50 * C).trans hB₆
  have hUG : LatticeKappa.IsGField G U' := fun i x ↦ by
    rw [hU', ← GField.toConfig_cast]
    exact Subtype.prop _
  have hU (i) (x) (hx : x ∈ SequenceOperators.bondsOf (D.toSeqDom.ef ⁻¹' S.toTorus W) i) :
      U' i x = supportedConfigValue D.toSeqDom (D.toSeqDom.ef ⁻¹' S.toTorus W)
        (restrictSupport D.toSeqDom (D.toSeqDom.ef ⁻¹' S.toTorus W) U') i x := by
    have hx' : (i, x) ∈ supportBondSet D.toSeqDom (D.toSeqDom.ef ⁻¹' S.toTorus W) := hx
    rw [supportedConfigValue, dite_eq_left hx']
    rfl
  have hφ {φ} (hφ : IsLandauFamilyOn D.toSeqDom hG (S.toTorus W) (V₀.toLayer D) U' ρ B₆ φ) {B}
      (hB : B ∈ rowPolydisc G (LBond D.toSeqDom) ρ) := h.eq_movedForm hU hρ hB₀ hs hB
    (hφ.complex B (rowPolydisc_subset_rowPolydiscC hB)) (hφ.real B hB)
  refine ⟨⟨_, (h.isLandauFamilyOn hU hUG hρ).mono le_rfl (fun B _ A hA ↦ ⟨hA.1, hA.2, hA.3.trans
      (mul_le_mul_of_nonneg_right hB₆ (norm_nonneg B))⟩) fun _ _ _ hA ↦ hA⟩,
    h.isLandauUniqueOn hU hρ hB₀ hs, fun φ hf B hB ↦ ?_, fun φ hf B hB x ↦ ?_⟩
  · rw [hφ hf hB, ← D.ef_preimage_toTorus]
    exact h.supportedMinimalField hU hB.1 (hB.2.trans_lt hρ)
  · rw [hφ hf hB]
    exact h.principalAdmissibleTransformation_mem hU hB.1 (hB.2.trans_lt hρ) x

end DomainSeq

variable [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **A continuation of a minimal configuration is a base of the background field** (Core,
`lem:support-moved-minimiser`, `eq:support-moved-bounds`): there are a block size `L^{e₁}`, a
separation `R₀`, a cutoff `a₀` and a constant `B₀`, which depend on `G`, `L` and the log radius
only, such that for every cutoff `a ≤ a₀` and every bound `B` of the constants `B₆ ≥ B₀` there are
a constant `ε₁` of regularity and a radius `r₁` with the following property.  For every support
`W`, data `V₀` regular on `W` with `ε₁`, a configuration `U₀` minimal in the class with the cutoff
`a`, and every continuation `U` of `U₀`, the configuration `U` is a base of the background field on
the polydiscs of radius `ρ ≤ r₁`, with the constant `B₆`.

The number `B₀` is `50` times the constant of upstream's moved minimiser of the inner domain; the
factor `50` is the price of the change of the continuation in the norms
(`backgroundFieldNorm_le_of_eqOn_bondsOf`).  It is the constant `C_mm` of the Core. -/
theorem exists_isSupportBackgroundBase [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL : 3 ≤ L) :
    ∃ (e₁ R₀ : ℕ) (a₀ B₀ : ℝ), 0 < a₀ ∧ ∀ a, 0 < a → a ≤ a₀ → ∀ B : ℝ, ∃ ε₁ > 0, ∃ r₁ > 0,
      ∀ B₆, B₀ ≤ B₆ → B₆ ≤ B → HoldsOnSupportsAt L e₁ R₀ fun {S} {_} {_} {_} _ D W ↦
        ∀ (V₀ : Data G S) (U₀ : SupportField G W), IsRegularData hr D W V₀ ε₁ →
          IsMinimal hr D W hG a V₀ U₀ → ∀ U : GField G S.size, SupportField.restrict W U = U₀ →
          ∀ ρ ≤ r₁, D.IsSupportBackgroundBase hG W a V₀ U ρ B₆ := by
  obtain ⟨m₁, R₁, R₂, ϱ, a₀, C, a₅, hm₁, ha₀, hC, ha₅, H⟩ := exists_isSupportLandauChart hG hL
  have hL₀ : 0 < L := by omega
  have hc₁ := regAvgSmallConst_pos G hr.pos hL₀
  obtain ⟨e₁, hme, hLe⟩ : ∃ e₁, m₁ ≤ e₁ ∧ L * R₂ * L ^ m₁ ≤ L ^ e₁ :=
    ⟨L * R₂ + m₁, Nat.le_add_left _ _, by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le⟩
  obtain ⟨R₀, hR₂, hR27, hR2L, hRϱ⟩ : ∃ R₀, R₂ + 1 ≤ R₀ ∧ 27 ≤ R₀ ∧ 2 * L ≤ R₀ ∧ ⌈ϱ⌉₊ ≤ R₀ :=
    ⟨R₂ + 1 + 27 + 2 * L + ⌈ϱ⌉₊, by omega, by omega, by omega, by omega⟩
  refine ⟨e₁, R₀, min a₀ (regAvgSmallConst G r L),
    50 * C, lt_min ha₀ hc₁, fun a ha haa B ↦ ?_⟩
  obtain ⟨ε₁, hε₁, r', hr', h⟩ := H a ha (haa.trans (min_le_left _ _))
  have hB : 0 < 50 * |B| + 2 * C + 1 := by positivity
  refine ⟨min ε₁ (avgDomainConst N r L), lt_min hε₁ (avgDomainConst_pos hr.pos hL₀),
    min (r' / 2) (a₅ / (50 * |B| + 2 * C + 1)), lt_min (half_pos hr') (div_pos ha₅ hB), ?_⟩
  intro B₆ hB₀ hB₆ S e he R _ D hD heM W V₀ U₀ hV hmin U hU ρ hρ
  obtain rfl : S.L = L := hD.L_eq
  let D₁ := D.reblock e₁ hD.eM₁_le
  let D₂ := D₁.reblock m₁ hme
  have hR₁ : R₀ ≤ R * S.L ^ (e - e₁) := hD.le_reblock_R
  let W₁ : D₁.Support m₁ (hme.trans heM) (R₂ + 1) := (W.reblock hD.eM₁_le).mono hme hR₂
  let W₂ : D₂.Support m₁ (hme.trans heM) (R₂ + 1) := W₁.reblock hme
  have hRM : 2 * S.L ≤ R * S.L ^ (e - e₁) * S.L ^ (e₁ - m₁) * S.L ^ m₁ :=
    (hR2L.trans hR₁).trans <| (Nat.le_mul_of_pos_right _ (pow_pos S.L_pos _)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos S.L_pos _))
  have hM₁ : 2 ≤ (R₂ + 1) * S.L ^ m₁ := (by omega : 2 ≤ S.L).trans <|
    (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hW₂ := D₂.ef_preimage_toTorus W.sites
  have hV' : SupportedRegularData D₂.toSeqDom (D₂.toSeqDom.ef ⁻¹' S.toTorus W.sites)
      (V₀.toLayer D₂) ε₁ := by
    rw [hW₂]
    exact fun j μ ν x hp hc ↦ ((W₂.isRegularData_iff hr (by omega) hRM (min_le_right _ _)).1 hV
      j μ ν x hp hc).trans (min_le_left _ _)
  have hmin' : SupportedMinimalField D₂.toSeqDom hG (D₂.toSeqDom.ef ⁻¹' S.toTorus W.sites) a
      (V₀.toLayer D₂) (restrictSupport D₂.toSeqDom (D₂.toSeqDom.ef ⁻¹' S.toTorus W.sites)
        (U.toConfig.cast D₂.size_eq_N0)) := by
    rw [hW₂, ← SupportField.toSupported_restrict, hU]
    exact (supportedMinimalField_toSupported_iff hr hRM
      (DomainSeq.supportCollar_iff.2 (W₂.hasCollar hM₁)) hG ha.le
      (haa.trans (min_le_right _ _))).2 hmin
  have hϱ' : ϱ ≤ ((R * S.L ^ (e - e₁) * S.L ^ e₁ : ℕ) : ℝ) :=
    (Nat.le_ceil ϱ).trans (Nat.cast_le.2 ((hRϱ.trans hR₁).trans
      (Nat.le_mul_of_pos_right _ (pow_pos S.L_pos _))))
  have huniv (hu : D₁.toSeqDom.ef ⁻¹' S.toTorus W.sites = univ) :
      S.toTorus W.sites = univ := by
    have hu' : (W.sites : Set (Site S.size)) = univ := eq_univ_of_forall fun x ↦ by
      have hx : Site.cast D₁.size_eq_N0 x ∈ Site.cast D₁.size_eq_N0 '' (W.sites : Set _) := by
        rw [← D₁.ef_preimage_toTorus, hu]
        exact mem_univ _
      simpa using hx
    rw [Finset.coe_eq_univ.1 hu', S.toTorus_univ]
  obtain ⟨hΩ, F, F₀, hchart⟩ := h D₁.toSeqDom rfl hme hLe (hR27.trans hR₁) hϱ'
    hD.ten_mul_lt_toSeqDom_reblock (S.toTorus W.sites)
    (W₁.retainedSupportWideCollar (Nat.lt_succ_self _)) huniv (V₀.toLayer D₂) _
    (Data.toLayer_mem D₂ V₀) hV' hmin'
  refine ((D₂.isSupportBackgroundBase_of_isSupportLandauChart hchart ?_ hB₀ ?_).of_reblock
    (he' := hme)).of_reblock (he' := hD.eM₁_le)
  · linarith [hρ.trans (min_le_left _ _)]
  · have h₁ := (le_div_iff₀ hB).1 (hρ.trans (min_le_right _ _))
    have h₂ : B₆ ≤ |B| := hB₆.trans (le_abs_self _)
    rcases le_total ρ 0 with h₀ | h₀
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) h₀).trans ha₅.le
    · nlinarith

/-- There are numbers of `thm:background-field` with given `C_d ≥ 1`, `B₆ ≥ 0` and rate `δ₂ > 0`,
and with `C'_d` beyond a given bound. -/
theorem BackgroundFieldNumbers.exists_le_Cd' {Cd B₆ δ₂ : ℝ} (hCd : 1 ≤ Cd) (hB₆ : 0 ≤ B₆)
    (hδ₂ : 0 < δ₂) (c : ℝ) :
    ∃ Kd : BackgroundFieldNumbers, Kd.Cd = Cd ∧ Kd.B₆ = B₆ ∧ Kd.δ₂ = δ₂ ∧ c ≤ Kd.Cd' :=
  ⟨{  Cd := Cd
      Cd' := max (1 + 4 * Cd) c
      Ccf := 1
      B₆ := B₆
      B₆' := 0
      δ₂ := δ₂
      one_le_Cd := hCd
      one_add_four_mul_Cd_le := le_max_left _ _
      Ccf_pos := one_pos
      B₆_nonneg := hB₆
      B₆'_nonneg := le_rfl
      δ₂_pos := hδ₂ }, rfl, rfl, rfl, le_max_right _ _⟩

namespace MinimiserConstants

/-- **`HasSupportMovedMinimiser` holds in the regime of `thm:minimiser`** (Core,
`lem:support-moved-minimiser`): there is a constant `B₀` such that for the numbers `K` of the
regime, all `Kd` with bounded `C_d` and `B₀ ≤ B₆ ≤ B` and with a large enough `C'_d` satisfy the
hypothesis.  The bound of `C'_d` depends on `K`; see the implementation notes. -/
theorem eventually_hasSupportMovedMinimiser [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL : 3 ≤ L) :
    ∃ B₀ : ℝ, ∀ᶠ K in orbitRegime L hr hG, ∀ Cd B : ℝ, ∃ c : ℝ,
      ∀ Kd : BackgroundFieldNumbers, Kd.Cd ≤ Cd → B₀ ≤ Kd.B₆ → Kd.B₆ ≤ B → c ≤ Kd.Cd' →
        HasSupportMovedMinimiser K hr hG Kd := by
  obtain ⟨e₁, R₀, a₀, B₀, ha₀, H⟩ := exists_isSupportBackgroundBase (G := G) (L := L) hr hG hL
  refine ⟨B₀, (eventually_holds ⟨e₁, R₀, fun _ _ ↦ a₀, fun _ _ ↦ ha₀⟩).mono fun K hK Cd B ↦ ?_⟩
  obtain ⟨ε₁, hε₁, r₁, hr₁, h⟩ := H K.a₀v K.a₀v_pos hK.a₀v_le B
  refine ⟨max (K.a₁v / ε₁) (|Cd| * K.a₁v / r₁), fun Kd hCd hB₀ hB hc ↦ ?_⟩
  refine (h Kd.B₆ hB₀ hB).mono (fun D W hD _ _ V₀ U₀ ε hε hε' hV₀ hU₀ U hU ↦ ?_) hK.e₀_le hK.R₀_le
  have h1 : K.a₁v ≤ Kd.Cd' * ε₁ := (div_le_iff₀ hε₁).1 ((le_max_left _ _).trans hc)
  have h2 : |Cd| * K.a₁v ≤ Kd.Cd' * r₁ := (div_le_iff₀ hr₁).1 ((le_max_right _ _).trans hc)
  have hC := Kd.Cd'_pos
  refine hD V₀ U₀ (hV₀.mono (le_of_mul_le_mul_left (hε'.trans h1) hC)) hU₀ U hU _
    (le_of_mul_le_mul_left ?_ hC)
  calc Kd.Cd' * (Kd.Cd * ε) = Kd.Cd * (Kd.Cd' * ε) := by ring
    _ ≤ |Cd| * K.a₁v := mul_le_mul (hCd.trans (le_abs_self _)) hε' (by positivity) (abs_nonneg _)
    _ ≤ _ := h2

/-- **`thm:background-field` holds on the supports in the regime of `thm:minimiser`** (Core,
`thm:background-field`(ii), (iii), `thm:support`): `HasSupportBackgroundField` for the same numbers
`Kd` as in `eventually_hasSupportMovedMinimiser` and all numbers of `thm:propagators`.  So it is not
a hypothesis at these numbers. -/
theorem eventually_hasSupportBackgroundField [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL : 3 ≤ L) :
    ∃ B₀ : ℝ, ∀ᶠ K in orbitRegime L hr hG, ∀ Cd B : ℝ, ∃ c : ℝ,
      ∀ Kd : BackgroundFieldNumbers, Kd.Cd ≤ Cd → B₀ ≤ Kd.B₆ → Kd.B₆ ≤ B → c ≤ Kd.Cd' →
        ∀ Pn : PropagatorNumbers L K.R₂, HasSupportBackgroundField K hr hG Pn Kd :=
  (eventually_hasSupportMovedMinimiser hr hG hL).imp fun _ h ↦ h.mono fun _ hK Cd B ↦
    (hK Cd B).imp fun _ hc Kd h₁ h₂ h₃ h₄ ↦ (hc Kd h₁ h₂ h₃ h₄).hasSupportBackgroundField

/-- **The numbers of `lem:support-moved-minimiser` exist** (Core): for every `C_d ≥ 1` and the
numbers `K` of the regime of `thm:minimiser`, there are numbers `Kd` with this `C_d` at which
`HasSupportMovedMinimiser` holds.  Where `Kd` is shared with other results, use
`eventually_hasSupportMovedMinimiser`, which is about all `Kd` in a range. -/
theorem eventually_exists_hasSupportMovedMinimiser [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (hL : 3 ≤ L) {Cd : ℝ} (hCd : 1 ≤ Cd) :
    ∀ᶠ K in orbitRegime L hr hG,
      ∃ Kd : BackgroundFieldNumbers, Kd.Cd = Cd ∧ HasSupportMovedMinimiser K hr hG Kd := by
  obtain ⟨B₀, h⟩ := eventually_hasSupportMovedMinimiser (G := G) hr hG hL
  refine h.mono fun K hK ↦ ?_
  obtain ⟨c, hc⟩ := hK Cd (max B₀ 0)
  obtain ⟨Kd, h₁, h₂, -, h₃⟩ :=
    BackgroundFieldNumbers.exists_le_Cd' hCd (le_max_right B₀ 0) one_pos c
  exact ⟨Kd, h₁, hc Kd h₁.le (h₂ ▸ le_max_left _ _) h₂.le h₃⟩

end MinimiserConstants

end CoreLean.WilsonLoop
