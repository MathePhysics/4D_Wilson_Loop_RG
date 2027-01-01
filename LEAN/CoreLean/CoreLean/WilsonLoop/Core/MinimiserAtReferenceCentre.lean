module

public import CoreLean.WilsonLoop.Core.LocalisedOperators
public import CoreLean.WilsonLoop.Core.MinimiserDerivativeComplex
public import CoreLean.WilsonLoop.Core.MinimiserRealRows
public import CoreLean.WilsonLoop.Core.RealRowReblock
public import CoreLean.WilsonLoop.Core.SupportContinuation

/-!
# The derivative of a minimiser about the centre of a reference field

Let `U` be a reference field on `X`, and let `V₀` be its averages on the bonds of the layers in
`Y ⊆ X`.  The minimal configuration of `V₀` on `Y` is the base of the background field, and it is
continued outside `Y` by `U`: with the same values in the layer `0`, the continued field is regular
on `X`.  So the operators exist at the small moves of this base, and the gauged minimiser is
holomorphic in the rows with the derivative `ia₀(H₁𝔡 - Dκ)` (Core, `lem:complex-minimisers`,
`eq:flow-derivative`), on a polydisc whose radius depends on the numbers of the theory only.

## Main definitions

* `CoreLean.WilsonLoop.LocalisedSetting.continuedField`: a field on `Y`, continued by a field on
  `X`.
* `CoreLean.WilsonLoop.DomainSeq.cutBackgroundField`: the background field, with the projection to
  the forms on the support for the rows outside the polydisc.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_isContinuedAt_centre`.

## References

* Core `lem:complex-minimisers`, `lem:support-continuation`, `eq:flow-derivative`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

/-! ### Families which agree near a row -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete WalkLocal
  RetainedGauge Filter

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput}
  {Ω : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
  {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {φ φ' : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}

/-- The properties of a real row concern the family near the row only. -/
theorem IsRealRow.congr_of_eventuallyEq [CompactSpace G.carrier] {ε : ℝ} {B : LBond S → Matrix (Fin N) (Fin N) ℂ}
    (h : IsRealRow hG Ω U V₀ φ ε B) (hBl : ∀ c, B c ∈ G.lie)
    (heq : ∀ᶠ B' in 𝓝 B, (∀ c, B' c ∈ G.lie) → φ' B' = φ B') : IsRealRow hG Ω U V₀ φ' ε B := by
  have hB : φ' B = φ B := heq.self_of_nhds hBl
  have hline (δ : LBond S → Matrix (Fin N) (Fin N) ℂ) :
      Tendsto (fun t : ℝ ↦ B + t • δ) (𝓝 0) (𝓝 B) := by
    have h₁ : Continuous fun t : ℝ ↦ B + t • δ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h₂ := h₁.tendsto 0
    rwa [zero_smul, add_zero] at h₂
  refine ⟨?_, ?_, ?_, h.regular, ?_, ?_⟩
  · rw [hB]; exact h.transform_mem
  · rw [hB]; exact h.critical
  · rw [hB]; exact h.data_eq
  · rw [hB]; exact h.regular_layerData
  · rw [hB]
    obtain ⟨ρ, B₆, ψ, hρ, hψ, hc⟩ := h.centre
    refine ⟨ρ, B₆, ψ, hρ, hψ, fun μ x hx δ hδ ↦ ?_⟩
    filter_upwards [hc μ x hx δ hδ, (hline δ).eventually heq] with t ht ht'
    rw [ht' fun c ↦ G.add_mem_lie G.isClosed_mats (hBl c) (by
      change t • δ c ∈ G.lie
      rw [← Complex.coe_smul]; exact G.smul_mem_lie (hδ c) t)]
    exact ht

end CoreLean.RetainedVariational

namespace CoreLean.WilsonLoop

open SequenceIndex SequenceOperators SmallFieldBlocks WalkLocal BlockFormDirichlet PairConcrete
  RetainedVariational Blocks

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {R R' : ℕ}

/-- **The background field of the rows, cut off at the support**: the background field
(`supportBackgroundField`), projected to the forms on the bonds of `W`; on the polydisc this is the
background field. -/
def DomainSeq.cutBackgroundField [NeZero N] [NeZero R] (D : DomainSeq S e he R) (hG : G.LieInput)
    (W : Finset (Site S.size)) (V₀ : Data G S) (U₀ : GField G S.size) (ρ B₆ : ℝ)
    (B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) :
    Form1 N (SequenceAverages.N0 D.toSeqDom) :=
  piF1 hG (D.toSeqDom.ef ⁻¹' S.toTorus W) (D.supportBackgroundField hG W V₀ U₀ ρ B₆ B)

/-- On the polydisc the cut-off background field is the background field. -/
theorem DomainSeq.cutBackgroundField_eq [NeZero N] [CompactSpace G.carrier] [NeZero R]
    {D : DomainSeq S e he R} {hG : G.LieInput} {W : Finset (Site S.size)} {a₀v ρ B₆ : ℝ}
    {V₀ : Data G S} {U₀ : GField G S.size}
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆)
    {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
    (hB : B ∈ rowPolydiscC G (LBond D.toSeqDom) ρ) :
    D.cutBackgroundField hG W V₀ U₀ ρ B₆ B = D.supportBackgroundField hG W V₀ U₀ ρ B₆ B :=
  (h.isLandauFamilyOn_supportBackgroundField.complex B hB).piF1_eq

/-- The cut-off background field is a Landau family as well. -/
theorem DomainSeq.isLandauFamilyOn_cutBackgroundField [NeZero N] [CompactSpace G.carrier]
    [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput} {W : Finset (Site S.size)}
    {a₀v ρ B₆ : ℝ} {V₀ : Data G S} {U₀ : GField G S.size}
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆) :
    IsLandauFamilyOn D.toSeqDom hG (S.toTorus W) (V₀.toLayer D) (U₀.toConfig.cast D.size_eq_N0)
      ρ B₆ (D.cutBackgroundField hG W V₀ U₀ ρ B₆) := by
  have hφ := h.isLandauFamilyOn_supportBackgroundField
  refine ⟨fun B hB ↦ ?_, fun B hB ↦ ?_, fun B hB ↦ ?_⟩
  · exact ((LinearMap.toContinuousLinearMap (piF1 hG (D.toSeqDom.ef ⁻¹' S.toTorus W))).analyticAt
      _).comp_of_eq (hφ.analyticOnNhd B hB) rfl
  · rw [cutBackgroundField_eq h hB]; exact hφ.complex B hB
  · rw [cutBackgroundField_eq h ⟨fun c ↦ G.lie_subset_lieC (hB.1 c), hB.2⟩]; exact hφ.real B hB

namespace LocalisedSetting

/-- **A field on `Y`, continued by a field on `X`** (Core, `lem:support-continuation`), and by `1`
on the bonds which are not bonds of `X`. -/
def continuedField (𝔖 : LocalisedSetting he R he' R') (U : SupportField G 𝔖.X)
    (c : SupportField G 𝔖.Y) : GField G S.size :=
  c.extend (U.extend 1)

/-- The continued field is `1` at the bonds which are not bonds of `X`. -/
theorem retainedBaseGaugeExtension_continuedField [NeZero R'] (𝔖 : LocalisedSetting he R he' R')
    (U : SupportField G 𝔖.X) (c : SupportField G 𝔖.Y) {m : ℕ} (hm : m ≤ e') :
    retainedBaseGaugeExtension (S := (𝔖.D'.reblock m hm).toSeqDom)
      (Site.cast (𝔖.D'.reblock m hm).size_eq_N0 '' (𝔖.X : Set (Site S.size)))
      ((𝔖.continuedField U c).toConfig.cast (𝔖.D'.reblock m hm).size_eq_N0) =
      (𝔖.continuedField U c).toConfig.cast (𝔖.D'.reblock m hm).size_eq_N0 := by
  have hsize := (𝔖.D'.reblock m hm).size_eq_N0
  funext μ x
  obtain ⟨x, rfl⟩ := Site.cast_surjective hsize x
  unfold retainedBaseGaugeExtension
  split_ifs with h
  · rfl
  · rw [Config.cast_apply_cast]
    have hb : (μ, x) ∉ bondsIn 𝔖.X := fun hb ↦ h ⟨⟨x, (mem_bondsIn.1 hb).1, rfl⟩,
      ⟨x + unit S.size μ, (mem_bondsIn.1 hb).2, Site.cast_add_unit hsize x μ⟩⟩
    have hb' : (μ, x) ∉ bondsIn 𝔖.Y := fun h' ↦ hb (bondsIn_mono 𝔖.Y_subset_X h')
    have h₁ : 𝔖.continuedField U c μ x = 1 :=
      (SupportField.extend_of_notMem (U.extend 1) c hb').trans (SupportField.extend_of_notMem 1 U hb)
    exact (congrArg (fun g : G.carrier ↦ (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)) h₁).symm

/-- **The minimal configuration equals the reference field in the layer `0`** (Core,
`def:averages`): a field on `Y` whose averages are those of `U` has the values of `U` at the bonds of
`Y` with no end in `Ω'₁`. -/
theorem eq_of_mem_fieldsWithData [NeZero N] [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
    (𝔖 : LocalisedSetting he R he' R') {U : SupportField G 𝔖.X} {V₀ : Data G S}
    (hV₀ : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      V₀ i b.1 b.2 = Data.averages hr (U.extend 1) i b.1 b.2)
    {c : SupportField G 𝔖.Y} (hc : c ∈ fieldsWithData hr 𝔖.D' 𝔖.Y V₀)
    (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.Y) (h₁ : b.2 ∉ 𝔖.D'.Ω 1)
    (h₂ : b.2 + unit _ b.1 ∉ 𝔖.D'.Ω 1) : c ⟨b, hb⟩ = U.extend 1 b.1 b.2 := by
  obtain ⟨μ, x⟩ := b
  obtain ⟨h₃, h₄⟩ := mem_bondsIn.1 hb
  have e₁ (T : Finset (Site S.size)) :
      (S.cells 0 (Nat.zero_le _)).centre (x.cast S.cellNum_zero.symm) ∈ T ↔ x ∈ T := by
    rw [S.centre_cells_zero_cast]
  have e₂ (T : Finset (Site S.size)) :
      (S.cells 0 (Nat.zero_le _)).centre (x.cast S.cellNum_zero.symm + unit (S.cellNum 0) μ) ∈ T ↔
        x + unit _ μ ∈ T := by rw [S.centre_cells_zero_cast_add_unit]
  have hlayer : (μ, x.cast S.cellNum_zero.symm) ∈ 𝔖.D'.layerBonds 0 (Nat.zero_le _) :=
    𝔖.D'.mem_layerBonds_zero.2 ⟨fun h ↦ h₁ ((e₁ _).1 h), fun h ↦ h₂ ((e₂ _).1 h)⟩
  have h₅ := hc 0 (Nat.zero_le _) (μ, x.cast S.cellNum_zero.symm) hlayer ((e₁ 𝔖.Y).2 h₃)
    ((e₂ 𝔖.Y).2 h₄)
  rw [hV₀ 0 (Nat.zero_le _) _ hlayer (Scales.mem_bondsWithin.2 ⟨(e₁ 𝔖.Y).2 h₃, (e₂ 𝔖.Y).2 h₄⟩),
    Data.averages_apply_of_le hr _ (Nat.zero_le _), S.fieldAverage_zero_apply hr _ S.cellNum_zero,
    S.fieldAverage_zero_apply hr _ S.cellNum_zero, Site.cast_cast_symm] at h₅
  exact (SupportField.extend_of_mem V₀.background c hb).symm.trans h₅

/-- **The derivative of a minimiser about the centre of a reference field** (Core,
`lem:complex-minimisers`, `eq:flow-derivative`): there are `m₁ ≥ mMin`, `n₁` and `C`, such that for
the numbers `K` of the minimiser with `eM₁ ≥ n₁` and `Kd` of the moved minimiser there are `a > 0`
with `C'_d a ≤ a^v_1`, `ϑ > 0` and `r' > 0` with the following property.  Let `U` be a field on `X`
which is regular for the given sequence with the constant `ϑ`, let `V₀` be data which are the
averages of `U` on the bonds of the layers in `Y`, and let `F` be the minimal configuration of `V₀`
on `Y`, continued by `U`.  Then `(V₀, F)` is a base of the background field, and at every complex
row of the polydisc of radius `r'` the gauged minimiser `c` is a continuation of the real ones, with
the charts, the operators, and the derivative `ia₀(H₁𝔡 - Dκ)c` along every curve of rows with a
derivative in `𝔤^c`. -/
theorem exists_isContinuedAt_centre [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) (hodd : Odd L)
    (mMin : ℕ) :
    ∃ (m₁ n₁ : ℕ) (C : ℝ), mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ m₁ ≤ n₁ ∧ 0 < C ∧
      ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG → ∀ {Kd : BackgroundFieldNumbers},
      HasSupportMovedMinimiser K hr hG Kd → n₁ ≤ K.eM₁ →
      ∃ a ϑ r' : ℝ, 0 < a ∧ Kd.Cd' * a ≤ K.a₁v ∧ 0 < ϑ ∧ 0 < r' ∧ r' ≤ Kd.Cd * a ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R']
        (𝔖 : LocalisedSetting he R he' R'), S.L = L → 27 ≤ R' → L * K.R₂ * K.M₁ ≤ S.L ^ e' →
      ∀ (he₁ : m₁ ≤ e') {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
        (∀ i, ∀ x ∈ 𝔖.Y, x ∈ 𝔖.D.Ω i → ∀ y, dinf y x ≤ S.L ^ e' * S.L ^ i → y ∈ 𝔖.X) →
      ∀ {U : SupportField G 𝔖.X}, U ∈ regularFields 𝔖.D 𝔖.X hG ϑ →
      ∀ {V₀ : Data G S}, (∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
        V₀ i b.1 b.2 = Data.averages hr (U.extend 1) i b.1 b.2) →
      ∀ {F : GField G S.size}, F = 𝔖.continuedField U
        (axialMinimiser hr 𝔖.D' 𝔖.Y hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V₀) →
      IsRegularData hr 𝔖.D' 𝔖.Y V₀ a ∧
      𝔖.D'.IsSupportBackgroundBase hG 𝔖.Y K.a₀v V₀ F (Kd.Cd * a) Kd.B₆ ∧
      ∀ B ∈ rowPolydiscC G (LBond (𝔖.D'.reblock m₁ he₁).toSeqDom) r',
        IsContinuedAt (S := (𝔖.D'.reblock m₁ he₁).toSeqDom) hG (S.toTorus 𝔖.Y)
          (F.toConfig.cast (𝔖.D'.reblock m₁ he₁).size_eq_N0) (V₀.toLayer (𝔖.D'.reblock m₁ he₁))
          (fun B ↦ aC (𝔖.D'.reblock m₁ he₁).toSeqDom •
            𝔖.D'.cutBackgroundField hG 𝔖.Y V₀ F (Kd.Cd * a) Kd.B₆ B) B ∧
        HasMoveCharts G (𝔖.D'.reblock m₁ he₁).toSeqDom
          (F.toConfig.cast (𝔖.D'.reblock m₁ he₁).size_eq_N0)
          (𝔖.D'.cutBackgroundField hG 𝔖.Y V₀ F (Kd.Cd * a) Kd.B₆ B) C ∧
        HasMoveOperators (S := (𝔖.D'.reblock m₁ he₁).toSeqDom) hG (S.toTorus 𝔖.Y)
          (F.toConfig.cast (𝔖.D'.reblock m₁ he₁).size_eq_N0)
          (𝔖.D'.cutBackgroundField hG 𝔖.Y V₀ F (Kd.Cd * a) Kd.B₆ B) ∧
        (B ∈ rowPolydisc G (LBond (𝔖.D'.reblock m₁ he₁).toSeqDom) r' →
          IsRealMove (S := (𝔖.D'.reblock m₁ he₁).toSeqDom) hG (S.toTorus 𝔖.Y)
            (F.toConfig.cast (𝔖.D'.reblock m₁ he₁).size_eq_N0)
            (𝔖.D'.cutBackgroundField hG 𝔖.Y V₀ F (Kd.Cd * a) Kd.B₆ B)) ∧
        ∀ (b : ℂ → LBond (𝔖.D'.reblock m₁ he₁).toSeqDom → Matrix (Fin N) (Fin N) ℂ)
          (δ : LBond (𝔖.D'.reblock m₁ he₁).toSeqDom → Matrix (Fin N) (Fin N) ℂ),
          b 0 = B → HasDerivAt b δ 0 → (∀ c, δ c ∈ G.lieC) →
          ∀ μ, ∀ x ∈ bondsOf ((𝔖.D'.reblock m₁ he₁).toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y) μ,
            HasDerivAt (fun σ ↦ (gaugedConfig (𝔖.D'.reblock m₁ he₁).toSeqDom
                (F.toConfig.cast (𝔖.D'.reblock m₁ he₁).size_eq_N0)
                (aC (𝔖.D'.reblock m₁ he₁).toSeqDom •
                  𝔖.D'.cutBackgroundField hG 𝔖.Y V₀ F (Kd.Cd * a) Kd.B₆ (b σ)) μ x :
                  Matrix (Fin N) (Fin N) ℂ))
              (configDeriv (S := (𝔖.D'.reblock m₁ he₁).toSeqDom) hG (S.toTorus 𝔖.Y)
                (F.toConfig.cast (𝔖.D'.reblock m₁ he₁).size_eq_N0)
                (aC (𝔖.D'.reblock m₁ he₁).toSeqDom •
                  𝔖.D'.cutBackgroundField hG 𝔖.Y V₀ F (Kd.Cd * a) Kd.B₆ B)
                (dataDeriv (S := (𝔖.D'.reblock m₁ he₁).toSeqDom)
                  (V₀.toLayer (𝔖.D'.reblock m₁ he₁)) δ B) μ x) 0 := by
  obtain ⟨m₁, R₁, ϑf, ϱ, C, hmMin, hm₂, hϑf, hC, hmain⟩ := exists_fderiv_gaugedConfig hG hL hodd mMin
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 25 + 5 * R₁ + ⌈ϱ⌉₊ := ⟨_, rfl⟩
  refine ⟨m₁, m₁ + n, C, hmMin, hm₂, Nat.le_add_right _ _, hC, ?_⟩
  intro K hK Kd hS hKe
  obtain ⟨a, ϑr, ha, haK, hϑr, hϑra, hrow⟩ :=
    exists_isRealRow_supportBackgroundField hr hG hL hK hS hϑf
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hB₃ : 0 < K.B₃ := one_pos.trans_le K.one_le_B₃
  have hB₆ := Kd.B₆_nonneg
  have hCd := Kd.one_le_Cd
  have hreg₀ := regAvgSmallConst_pos (G := G) hr.pos (by omega : 0 < L)
  have haa : a ≤ K.a₁v := (le_mul_of_one_le_left ha.le
    (by linarith only [hCd, Kd.one_add_four_mul_Cd_le])).trans haK
  -- the constant of the continued field
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 6 * N * (K.B₃ * (2 * (L : ℝ) ^ 2) + 1) := ⟨_, rfl⟩
  have hκ₀ : 0 < κ := by rw [hκ]; positivity
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min (min ϑr ϑf / κ)
    (min (ϑr / (2 * (L : ℝ) ^ 2)) (regAvgSmallConst G r L / (L : ℝ) ^ 2)) := ⟨_, rfl⟩
  have hϑp : 0 < ϑ := by rw [hϑ]; positivity
  have h₁ : κ * ϑ ≤ min ϑr ϑf := (le_div_iff₀' hκ₀).1 (hϑ ▸ min_le_left _ _)
  have h₂ : 2 * (L : ℝ) ^ 2 * ϑ ≤ ϑr :=
    (le_div_iff₀' (by positivity)).1 (hϑ ▸ (min_le_right _ _).trans (min_le_left _ _))
  have h₃ : (L : ℝ) ^ 2 * ϑ ≤ regAvgSmallConst G r L :=
    (le_div_iff₀' (by positivity)).1 (hϑ ▸ (min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨r', hr'⟩ : ∃ r' : ℝ, r' = min (ϑr / 2) (ϑf / (Kd.B₆ + 1)) := ⟨_, rfl⟩
  have hr'₀ : 0 < r' := by rw [hr']; positivity
  have hr'ϑ : r' < ϑr := (hr' ▸ min_le_left _ _ : r' ≤ ϑr / 2).trans_lt (by linarith only [hϑr])
  have hr'B : (Kd.B₆ + 1) * r' ≤ ϑf :=
    (le_div_iff₀' (by linarith only [hB₆])).1 (hr' ▸ min_le_right _ _)
  have hBr' : Kd.B₆ * r' ≤ ϑf := by linarith only [hr'B, hr'₀]
  have hr'f : r' ≤ ϑf := by
    have h₄ := mul_nonneg hB₆ hr'₀.le
    linarith only [hr'B, h₄]
  have haCd : a ≤ Kd.Cd * a := le_mul_of_one_le_left ha.le hCd
  have hr'C : r' < Kd.Cd * a := (hr'ϑ.trans_le hϑra).trans_le haCd
  refine ⟨a, ϑ, r', ha, haK, hϑp, hr'₀, hr'C.le, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hSL hR' hM he₁ heM₁ hs hX U hU V₀ hV₀ F hF
  obtain rfl := hSL
  have hL₁ : 1 < S.L := by omega
  -- the sizes
  have hMc : K.R₂ * K.M₁ ≤ S.L ^ e' :=
    (Nat.mul_le_mul_right K.M₁ (Nat.le_mul_of_pos_left K.R₂ S.L_pos)).trans hM
  have hpow : S.L ^ n * S.L ^ m₁ ≤ S.L ^ e' := by
    have h₄ : S.L ^ n * S.L ^ m₁ ≤ S.L ^ K.eM₁ := by
      rw [← pow_add]; exact Nat.pow_le_pow_right S.L_pos (by omega)
    exact h₄.trans ((Nat.le_mul_of_pos_left _ K.R₂_pos).trans hMc)
  have hnL : n < S.L ^ n := Nat.lt_pow_self hL₁
  have hm₁pos : 1 ≤ S.L ^ m₁ := Nat.one_le_pow _ _ S.L_pos
  have hsize₁ : (20 + 5 * R₁) * S.L ^ m₁ + 5 ≤ S.L ^ e' := by
    have h₄ : (25 + 5 * R₁) * S.L ^ m₁ ≤ S.L ^ n * S.L ^ m₁ := Nat.mul_le_mul_right _ (by omega)
    have h₅ : (25 + 5 * R₁) * S.L ^ m₁ = (20 + 5 * R₁) * S.L ^ m₁ + 5 * S.L ^ m₁ := by ring
    omega
  have hR₁ : R₁ * S.L ^ m₁ ≤ S.L ^ e' :=
    (Nat.mul_le_mul_right _ (by omega : R₁ ≤ S.L ^ n)).trans hpow
  have hϱ : ϱ ≤ ((S.L ^ e' : ℕ) : ℝ) := by
    refine (Nat.le_ceil ϱ).trans (Nat.cast_le.2 ?_)
    have h₄ : S.L ^ n ≤ S.L ^ n * S.L ^ m₁ := Nat.le_mul_of_pos_right _ hm₁pos
    omega
  have hR'e : S.L ^ e' ≤ R' * S.L ^ e' := Nat.le_mul_of_pos_left _ (by omega)
  have hfit : K.Fits 𝔖.D' :=
    { L_eq := rfl
      eM₁_le := K.eM₁_le_of_mul_le hMc
      R₂_mul_le := hMc.trans hR'e
      ten_mul_lt := K.ten_mul_lt_of_mul_le hMc he' }
  have hten : 10 * S.L ^ K.eM₁ < S.L ^ S.mT := hfit.ten_mul_lt
  have hten₁ : 10 * S.L ^ m₁ < S.L ^ S.mT :=
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right S.L_pos (by omega))).trans_lt hten
  have hmT : 2 ≤ S.mT := by
    have h₄ : S.L ^ m₁ < S.L ^ S.mT := by omega
    have h₅ := (Nat.pow_lt_pow_iff_right hL₁).1 h₄
    omega
  have hell : 16 ≤ Lattices.ellT S.L S.mT := by
    have h₄ : (10 : ℝ) ≤ (S.L : ℝ) ^ S.mT := by exact_mod_cast (by omega : 10 ≤ S.L ^ S.mT)
    rw [Lattices.ellT]; linarith only [h₄]
  -- the minimal configuration
  have hsY := (LocalisedSetting.isSupport_iff.1 hs).2
  have hR₂ : 5 < K.R₂ := by have := K.twentyOne_mul_le_R₂; omega
  have H := hK.minimiserHyp hfit hs.toSupport
  have hRM := H.two_mul_L_le
  have havg : IsRegularData hr 𝔖.D' 𝔖.Y (Data.averages hr (U.extend 1)) (2 * ((S.L : ℝ) ^ 2 * ϑ)) :=
    isRegularData_averages_extend_of_mem_regularFields hr 𝔖.D' hRM H.hasCollar 𝔖.D 𝔖.Ω_subset
      𝔖.Y_subset_X hG hϑp.le h₃ hU 1
  have hV₀reg : IsRegularData hr 𝔖.D' 𝔖.Y V₀ (2 * ((S.L : ℝ) ^ 2 * ϑ)) := by
    have heq : V₀.EqOnLayers 𝔖.D' 𝔖.Y (Data.averages hr (U.extend 1)) :=
      ⟨fun j hj b hb h₄ h₅ ↦ hV₀ j hj b hb (Scales.mem_bondsWithin.2 ⟨h₄, h₅⟩)⟩
    exact (heq.isRegularData_iff hRM H.hasCollar).2 havg
  have hε : 2 * ((S.L : ℝ) ^ 2 * ϑ) ≤ ϑr := by rw [← mul_assoc]; exact h₂
  have hε₀ : 0 ≤ 2 * ((S.L : ℝ) ^ 2 * ϑ) := by positivity
  obtain ⟨c, hc⟩ : ∃ c : SupportField G 𝔖.Y, c =
      axialMinimiser hr 𝔖.D' 𝔖.Y hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V₀ := ⟨_, rfl⟩
  rw [← hc] at hF
  have hcreg : c ∈ regularFields 𝔖.D' 𝔖.Y hG (K.B₃ * (2 * ((S.L : ℝ) ^ 2 * ϑ))) := by
    rw [hc]
    exact H.axialMinimiser_mem_regularFields _ hε₀ ((hε.trans hϑra).trans haa) hV₀reg
  have hcdata : c ∈ fieldsWithData hr 𝔖.D' 𝔖.Y V₀ := by
    rw [hc]
    exact (H.isMinimal_axialMinimiser (TransportRule.mean S hr hG)
      (hV₀reg.mono ((hε.trans hϑra).trans haa))).1.2
  -- the continued field is regular on `X`
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (K.B₃ * (2 * (S.L : ℝ) ^ 2) + 1) * ϑ := ⟨_, rfl⟩
  have hα₀ : 0 < α := by rw [hα]; positivity
  have hα₁ : K.B₃ * (2 * ((S.L : ℝ) ^ 2 * ϑ)) ≤ α := by
    rw [hα]; linarith only [hϑp]
  have hα₂ : ϑ ≤ α := by
    have h₄ : 0 ≤ K.B₃ * (2 * (S.L : ℝ) ^ 2) * ϑ := by positivity
    rw [hα]; linarith only [h₄]
  have hακ : 6 * N * α = κ * ϑ := by rw [hα, hκ]; ring
  have hFreg : SupportField.restrict 𝔖.X F ∈ regularFields 𝔖.D' 𝔖.X hG (κ * ϑ) := by
    rw [← hακ, hF]
    refine SupportField.restrict_extend_mem_regularFields_of_continuation 𝔖.Y_subset_X
      (M₁ := 10) le_rfl (fun x hx y hy ↦ ?_) hα₀ (regularFields_mono hα₁ hcreg)
      (B := U.extend 1) (fun b hb h₄ h₅ ↦ 𝔖.eq_of_mem_fieldsWithData hr hV₀ hcdata b hb h₄ h₅)
      (fun p hp _ ↦ ?_)
    · by_contra h₄
      refine hx (hsY x y hy ((not_lt.1 h₄).trans ?_))
      have h₅ : K.R₂ * 1 ≤ K.R₂ * S.L ^ K.eM₁ :=
        Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ S.L_pos)
      have h₆ := Nat.mul_le_mul h₅ hL
      have h₇ := K.twentyOne_mul_le_R₂
      omega
    · obtain ⟨x, μ, ν⟩ := p
      have h₄ := plaqDev_extend_le_of_mem_regularFields 𝔖.D hG hϑp.le hU 1 (Nat.zero_le _)
        (x := x) (ν := μ) (ρ := ν) (Finset.subset_inter (mem_plaquettesIn.1 hp).2 (by
          rw [𝔖.D.Ω_zero]; exact Finset.subset_univ _))
      rw [div_self (S.spacing_pos 0).ne', one_pow, mul_one] at h₄
      exact h₄.trans hα₂
  have hFc : SupportField.restrict 𝔖.Y F = c := by
    rw [hF]; exact SupportField.restrict_extend _ _
  -- the real rows
  obtain ⟨hbase, hdataReg, hreal⟩ := hrow 𝔖.D' hfit hM hR' hs.toSupport V₀ (hV₀reg.mono hε) F 𝔖.X
    𝔖.Y_subset_X (hFc.trans hc) (regularFields_mono (h₁.trans (min_le_left _ _)) hFreg)
  refine ⟨hV₀reg.mono (hε.trans hϑra), hbase, ?_⟩
  have hcells : RetainedBaseCells 𝔖.D'.toSeqDom m₁ := retained_base_cells he₁
  have hm₁K : m₁ ≤ K.eM₁ := (Nat.le_add_right m₁ n).trans hKe
  obtain ⟨hwide, hcol, hcell⟩ :=
    (hs.toSupport.mono (heM₁ := hm₁K.trans heM₁) hm₁K le_rfl).toSeqDom_reblock_conditions
      (he'' := hm₁K.trans heM₁) he₁ hR₂
  have hYΩ : 𝔖.D'.Ω 1 ⊆ 𝔖.Y := fun x hx ↦ hsY x x hx (by rw [dinf_self]; exact Nat.zero_le _)
  have hFreg' : SupportField.restrict 𝔖.X F ∈ regularFields (𝔖.D'.reblock m₁ he₁) 𝔖.X hG ϑf :=
    mem_regularFields_of_Ω_subset (D := 𝔖.D') (D' := 𝔖.D'.reblock m₁ he₁)
      (fun _ ↦ subset_rfl) (regularFields_mono (h₁.trans (min_le_right _ _)) hFreg)
  have hrows : ∀ B ∈ rowPolydisc G (LBond 𝔖.D'.toSeqDom) r',
      IsRealRow (S := 𝔖.D'.toSeqDom) hG (S.toTorus 𝔖.Y) (F.toConfig.cast 𝔖.D'.size_eq_N0)
        (V₀.toLayer 𝔖.D') (𝔖.D'.cutBackgroundField hG 𝔖.Y V₀ F (Kd.Cd * a) Kd.B₆) ϑf B := by
    intro B hB
    refine (hreal B hB.1 (hB.2.trans_lt hr'ϑ)).congr_of_eventuallyEq hB.1 ?_
    have h₄ : ∀ᶠ B' in 𝓝 B, ‖B'‖ < Kd.Cd * a :=
      continuousAt_id.norm.eventually_lt_const (hB.2.trans_lt hr'C)
    filter_upwards [h₄] with B' hB' hB'l
    exact DomainSeq.cutBackgroundField_eq hbase ⟨fun c ↦ G.lie_subset_lieC (hB'l c), hB'.le⟩
  have hmul : R' * S.L ^ (e' - m₁) * S.L ^ m₁ = R' * S.L ^ e' := DomainSeq.reblock_mul_pow S he₁ R'
  have h := hmain (𝔖.D'.reblock m₁ he₁).toSeqDom rfl rfl
    (Nat.le_of_mul_le_mul_right ((hR₁.trans hR'e).trans_eq hmul.symm) hm₁pos)
    (hϱ.trans (Nat.cast_le.2 (hR'e.trans_eq hmul.symm))) hmT hell hten₁ (S.toTorus 𝔖.Y)
    (Site.cast (𝔖.D'.reblock m₁ he₁).size_eq_N0 '' (𝔖.X : Set (Site S.size))) hwide hcol hcell
    (by rw [DomainSeq.ef_preimage_toTorus]; exact Set.image_mono 𝔖.Y_subset_X)
    (𝔖.retainedBaseNeighbourhood he₁ hYΩ hX hsize₁)
    (F.toConfig.cast (𝔖.D'.reblock m₁ he₁).size_eq_N0) (V₀.toLayer (𝔖.D'.reblock m₁ he₁))
    (by rw [← GField.toConfig_cast]; exact GField.isGField_toConfig _)
    (by rw [hF]; exact 𝔖.retainedBaseGaugeExtension_continuedField U c he₁)
    ((retainedBaseFieldBounds_iff_restrict_mem_regularFields (D := 𝔖.D'.reblock m₁ he₁)
      hϑf.le F).2 hFreg')
    (V₀.toLayer_mem (𝔖.D'.reblock m₁ he₁)) hdataReg
    (𝔖.D'.cutBackgroundField hG 𝔖.Y V₀ F (Kd.Cd * a) Kd.B₆) (Kd.Cd * a) r' Kd.B₆ hr'₀.le hr'C.le
    hr'f hB₆ hBr'
    ((isLandauFamilyOn_retainedBaseReblock_iff (S := 𝔖.D'.toSeqDom) he₁ hcells).2
      (DomainSeq.isLandauFamilyOn_cutBackgroundField hbase))
    (fun B ↦ piF1_idem hG _ _)
    (fun B hB ↦ (hrows B hB).reblock (S := 𝔖.D'.toSeqDom) he₁ hcells)
  intro B hB
  obtain ⟨hcont, hcharts, hops, hrealMove, hderiv⟩ := h B hB
  refine ⟨hcont, hcharts, hops, hrealMove, fun b δ hb₀ hb hδ μ x hx ↦ ?_⟩
  have hlevel := RetainedSmallField.level_size_all (𝔖.D'.reblock m₁ he₁).toSeqDom hmT
  exact hcont.hasDerivAt_gaugedConfig (fun j _ ↦ (Nat.add_le_add_left (by decide) _).trans (hlevel j))
    (fun δ' hδ' ↦ hderiv δ' hδ' μ x hx) hb₀ hb hδ

end LocalisedSetting

end CoreLean.WilsonLoop
