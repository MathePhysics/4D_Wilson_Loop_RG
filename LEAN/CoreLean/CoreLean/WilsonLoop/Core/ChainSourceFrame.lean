module

public import CoreLean.WilsonLoop.Core.BondLiftCovariance
public import CoreLean.WilsonLoop.Core.BoundaryFieldFrame
public import CoreLean.WilsonLoop.Core.ChainLabelField
public import CoreLean.WilsonLoop.Core.ParameterFieldDecay
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.TwoSidedMul

/-!
# The source of the third field in a frame

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the first step of the proof of
`lem:cut-source-size`.  The source `𝔧 = θ𝐉 + (1 - θ)Q_c^*θ₁μ` of `eq:cut-source` is formed at the
glued pair `𝒫₂ = (𝖢₂, 𝕁)`, and the bounds of the lemma hold for a pair `𝒫'₂` of which `𝒫₂` is the
transform by a complex transformation `k`.  "By covariance" the source is `Ad_k 𝔧'`, where `𝔧'` is
formed at `𝒫'₂`:

`𝔧' = θ²J(𝖢'₂) + θ(1 - θ)𝕁'₂ + (1 - θ)Q_c(𝖢'₂)^*θ₁μ'`,  `μ'(c) = I_c^*J(𝖢'₂)`,

and `𝔣' = Ad_k⁻¹ G̃(s₁)𝔧`, the source term `cubeForce`, is `G̃(s₁)𝔧'` in the frame `k`.

The covariance is needed near `𝒲₂` only, where `k` is bounded and the configuration `𝖢'₂` is in the
setting of the lift.

## Main definitions

* `CoreLean.WilsonLoop.Label.AreSmallOld.IsSourceFrame`: a pair `(𝐔, 𝐉)` is the transform by `k` of
  a pair `(𝐔', 𝐉')` near the sites of a set at which the source does not vanish, and the averages
  below the contributing bonds are in the charts of the group mean for both.

## Main statements

* `CoreLean.WilsonLoop.current_gauge_apply_of_mem_lieCStabilizer`: the current at a bond is
  covariant under a transformation which preserves `𝔤ᶜ` at the sites near the bond.
* `CoreLean.WilsonLoop.PairFrame.IsBoundedOn.norm_mul_norm_inv_le`: the transformation of a bounded
  frame has `‖k‖ ‖k⁻¹‖ ≤ 16`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.isGaugeChartAt_of_hasGaugeCharts`,
  `CoreLean.WilsonLoop.Label.AreSmallOld.isGaugeChartAt_of_eq_expMul_one`: the charts at a
  contributing bond, for a transformation with `‖k‖ ‖k⁻¹‖ ≤ K`, in general and in the setting of
  the supposition (b) of the lemma.
* `CoreLean.WilsonLoop.Label.AreSmallOld.pairSource_gauge_apply`: the source is covariant.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsSourceFrame.cubeForce_pairSource`: the source term of the
  field is formed with `𝔧'`.
* `CoreLean.WilsonLoop.Label.cutPairEntry_apply_eq_Ad`,
  `CoreLean.WilsonLoop.Label.AreSmallOld.pairSource_cutEntry_apply`: the second entry in the frame,
  and the formula for `𝔧'`.

## Implementation notes

* **The second entry is arbitrary** in the covariance.  The source reads the pair `(𝐔, 𝐉)` only, not
  the forms `K, ψ, p` of a frame, so a frame with zero forms is allowed.
* **The transformation of the pair and that of the frame may differ** in
  `IsSourceFrame.cubeForce_pairSource`: a third field may be formed in a frame `F` whose
  transformation is real, while the bounds of the source hold after a complex transformation `k`.
  Then the source term is formed with `Ad_{F⁻¹k} 𝔧'`.

## References

* Core `lem:cut-source-size`, `eq:cut-source`, `eq:cut-source-supposition`, `def:chain-fields`,
  `lem:boundary-field-third`, `prop:parameter-field`(iv), (vii), `eq:current-covariance`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  MultiscaleAverages

variable {N : ℕ} {G : GaugeGroup N}

/-! ### Transformations which are given near a site -/

/-- A transformation with values in the stabiliser of `𝔤ᶜ` on `V` agrees on `V` with one whose
values all lie there. -/
theorem exists_forall_mem_lieCStabilizer_eqOn {m : ℕ} {V : Finset (Site m)}
    {u : Site m → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ z ∈ V, u z ∈ G.lieCStabilizer) :
    ∃ v : Site m → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ z, v z ∈ G.lieCStabilizer) ∧
      ∀ z ∈ V, v z = u z := by
  classical
  refine ⟨fun z ↦ if z ∈ V then u z else 1, fun z ↦ ?_, fun z hz ↦ ite_eq_left hz⟩
  dsimp only
  split_ifs with hz
  exacts [hu z hz, one_mem _]

/-- The transforms of configurations which agree on the bonds of a set, by transformations which
agree on the set, agree there. -/
theorem EqOnBondsIn.gauge {m : ℕ} [NeZero m] {V : Finset (Site m)} {U U' : Config N m}
    {u v : Site m → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hU : EqOnBondsIn V U U')
    (h : ∀ z ∈ V, u z = v z) : EqOnBondsIn V (U.gauge u) (U'.gauge v) := fun b hb ↦ by
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  rw [Config.gauge, Config.gauge, hU b hb, h _ h₁, h _ h₂]

/-- **The current at a bond is covariant** (Core `eq:current-covariance`) under a complex
transformation which preserves `𝔤ᶜ` at the sites of the plaquettes of the bond. -/
theorem current_gauge_apply_of_mem_lieCStabilizer {m : ℕ} [NeZero m] (a : ℂ) (hG : G.LieInput)
    (U : Config N m) {u : Site m → (Matrix (Fin N) (Fin N) ℂ)ˣ} {x : Site m}
    (hu : ∀ z ∈ siteNbhd {x} 1, u z ∈ G.lieCStabilizer) (μ : Fin 4) :
    current a hG (U.gauge u) μ x = Ad (u x) (current a hG U μ x) := by
  obtain ⟨v, hv, hvu⟩ := exists_forall_mem_lieCStabilizer_eqOn hu
  have h := current_congr_of_eqOnBondsIn a hG
    (EqOnBondsIn.gauge (U := U) (fun _ _ ↦ rfl) fun z hz ↦ (hvu z hz).symm)
    (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ)
  rw [h, current_gauge_of_mem_lieCStabilizer a hG U hv, AdF1,
    hvu x (subset_siteNbhd _ _ (mem_singleton_self x))]

/-- **The transformation of a bounded frame has `‖k‖ ‖k⁻¹‖ ≤ 16`**: the norm of `Ad_{k⁻¹}` on all
matrices is `‖k⁻¹‖ ‖k‖`. -/
theorem PairFrame.IsBoundedOn.norm_mul_norm_inv_le {m : ℕ} {V : Finset (Site m)}
    {F : PairFrame N m} (h : F.IsBoundedOn G V) {x : Site m} (hx : x ∈ V) :
    ‖(F.gauge x : Matrix (Fin N) (Fin N) ℂ)‖ *
      ‖(((F.gauge x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 16 := by
  rw [mul_comm]
  refine Matrix.l2_opNorm_mul_l2_opNorm_le_of_forall (by norm_num) fun Z ↦ ?_
  simpa only [Ad, inv_inv] using h.norm_Ad_inv_le x hx Z

/-- The transport of `Ad_u A` is the transform of the transport of `A`. -/
theorem _root_.CoreLean.Form1.cast_AdF1 {m m' : ℕ} (h : m = m')
    (u : Site m → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N m) :
    Form1.cast h (AdF1 u A) = AdF1 (fun x ↦ u (x.cast h.symm)) (Form1.cast h A) := by
  subst h
  rfl

/-- **The setting of the lift at the trivial gauge field**, whose plaquettes are trivial: the form
is small in the blocks of the bond. -/
theorem _root_.CoreLean.SequenceOperators.IsBondLiftSetting.of_one {S : SeqDom} {a : ℝ}
    (ha : 0 ≤ a) {X : Form1 N (SequenceAverages.N0 S)} {c : LBond S}
    (h : ∀ i x, S.ef x ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2 →
      S.ef (x + unit _ i) ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2 → (S.L : ℝ) ^ c.1.1 * ‖X i x‖ ≤ a) :
    IsBondLiftSetting G a 1 X c := by
  refine ⟨fun _ _ ↦ G.carrier.one_mem, fun μ ν x _ ↦ ?_, h⟩
  have : 0 ≤ a * (a0 S / sp S.L S.k (c.1.1 - 1)) ^ 2 := by positivity
  simpa [plaq, hs, hs2, ntr] using this

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-! ### The second entry in the frame -/

/-- **The second entry of the glued pair in the frame `k`** (Core, the proof of
`lem:cut-source-size`): where the configuration of the pair is `𝐔'^k`, the entry
`θJ_𝖢 + (1 - θ)𝕁₂` is `Ad_k(θJ(𝐔') + (1 - θ)𝕁'₂)`, with `𝕁'₂ = Ad_k⁻¹ 𝕁₂`. -/
theorem cutPairEntry_apply_eq_Ad {hG : G.LieInput} {θ : Site C.size → ℝ}
    {c₂ U₂ U' : Config N C.size} {J₂ J₂' : Form1 N C.size}
    {k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {x : Site C.size} {μ : Fin 4}
    (hU : EqOnBondsIn (siteNbhd {x} 1) (ℓ.cutPairConfig P 𝒳 c₂ U₂) (U'.gauge k))
    (hk : ∀ z ∈ siteNbhd {x} 1, k z ∈ G.lieCStabilizer)
    (hJ : θ x ≠ 1 → J₂ μ x = Ad (k x) (J₂' μ x)) :
    ℓ.cutPairEntry P 𝒳 hG θ c₂ U₂ J₂ μ x = Ad (k x)
      ((θ x : ℂ) • current (C.spacing 0 : ℂ) hG U' μ x + (1 - θ x : ℂ) • J₂' μ x) := by
  rw [cutPairEntry, current_congr_of_eqOnBondsIn _ hG hU
      (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ),
    current_gauge_apply_of_mem_lieCStabilizer _ hG _ hk, Ad_add, Ad_smul, Ad_smul]
  by_cases hθ : θ x = 1
  · simp [hθ]
  · rw [hJ hθ]

namespace AreSmallOld

variable [NeZero N] {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
  {θ θ₁ : Site C.size → ℝ} {U U' : Config N C.size} {J J' J₂ : Form1 N C.size}
  {k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

omit [NeZero N] in
/-- **The formula for `𝔧'`** (Core, the proof of `lem:cut-source-size`):
`𝔧' = θ²J' + θ(1 - θ)𝕁'₂ + (1 - θ)Q_c^*θ₁μ`, for the second entry `θJ' + (1 - θ)𝕁'₂`. -/
theorem pairSource_cutEntry_apply (μ : Fin 4) (x : Site C.size) :
    h𝒳.pairSource 𝔟 hL θ θ₁ U (fun μ x ↦ (θ x : ℂ) • J μ x + (1 - θ x : ℂ) • J₂ μ x) μ x =
      ((θ x : ℂ) ^ 2 • J μ x + ((θ x : ℂ) * (1 - θ x)) • J₂ μ x) +
        h𝒳.pairSource 𝔟 hL θ θ₁ U 0 μ x := by
  simp only [pairSource, Form1.cast_apply_eq, cutSource, Site.cast_cast, Site.cast_rfl,
    Pi.zero_apply, smul_zero, zero_add, smul_add, smul_smul, sq]

/-! ### The covariance of the source -/

omit [NeZero N] in
/-- The averages of the outer part of the cut sequence have room for the paths of the transports. -/
theorem four_mul_hS_add_four_le_nn (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G)
    (hL : 28 ≤ C.L) (l : ℕ) :
    4 * hS outerSeq[h𝒳, hL, 𝔟].toSeqDom + 4 ≤
      nn (hS outerSeq[h𝒳, hL, 𝔟].toSeqDom) outerSeq[h𝒳, hL, 𝔟].toSeqDom.mT
        outerSeq[h𝒳, hL, 𝔟].toSeqDom.k l :=
  WalkLocal.nn_ge_of _ (show 3 ≤ C.L by omega) (show 2 ≤ C.mT by
    have := C.eM₂_add_two_le; have := C.eM_le_mT; omega) l

omit [NeZero N] in
/-- **The charts at a contributing bond** (Core `prop:relative-average`(ii)), for a configuration
which is `e^{iX}U₀` on the bonds in and between the blocks of `c`, with `U₀` and `X` in the setting
of the lift, and a transformation with `‖k‖ ‖k⁻¹‖ ≤ K` on these blocks. -/
theorem isGaugeChartAt_of_hasGaugeCharts {K a : ℝ} (ha : HasGaugeCharts G C.L K a)
    {c : LBond outerSeq[h𝒳, hL, 𝔟].toSeqDom}
    {U₀ : Config N (SequenceAverages.N0 outerSeq[h𝒳, hL, 𝔟].toSeqDom)}
    {X : Form1 N (SequenceAverages.N0 outerSeq[h𝒳, hL, 𝔟].toSeqDom)}
    (hc : IsBondLiftSetting G a U₀ X c)
    (hU : ∀ i z, (SeqDom.ef _ z, i) ∈ SeqDom.Bc _ c.1.1 c.1.2.1 c.1.2.2 →
      U'.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0 i z = moveC U₀ X i z)
    (hk : ∀ z ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c),
      ‖(k z : Matrix (Fin N) (Fin N) ℂ)‖ *
        ‖(((k z)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ K) :
    IsGaugeChartAt (U'.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0)
      (fun z ↦ k (z.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm)) c :=
  ha _ rfl (show 2 ≤ C.mT by have := C.eM₂_add_two_le; have := C.eM_le_mT; omega) _ _ X c hc hU _
    fun _ hz ↦ hk _ (DomainSeq.mem_bondCells_of_mem_blocks hz)

omit [NeZero N] in
/-- **The charts at a contributing bond, next to the surface** (Core `lem:cut-source-size`(b), the
case `U' = 1`): the configuration is `e^{ia₀A}` on the bonds in and between the blocks of `c`, with
`a_h‖A‖ ≤ a`. -/
theorem isGaugeChartAt_of_eq_expMul_one {K a : ℝ} (h : HasGaugeCharts G C.L K a) (ha : 0 ≤ a)
    {A : Form1 N C.size} {c : LBond outerSeq[h𝒳, hL, 𝔟].toSeqDom}
    (hc : c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟])
    (hA : ∀ b ∈ bondsIn (C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)),
      U' b.1 b.2 = expMul (C.spacing 0 : ℂ) A 1 b.1 b.2 ∧
        C.spacing (P.oldOrder n) * ‖A b.1 b.2‖ ≤ a)
    (hk : ∀ z ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c),
      ‖(k z : Matrix (Fin N) (Fin N) ℂ)‖ *
        ‖(((k z)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ K) :
    IsGaugeChartAt (U'.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0)
      (fun z ↦ k (z.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm)) c := by
  have hb {i : Fin 4} {z : Site (SequenceAverages.N0 outerSeq[h𝒳, hL, 𝔟].toSeqDom)}
      (hz : (SeqDom.ef _ z, i) ∈ SeqDom.Bc _ c.1.1 c.1.2.1 c.1.2.2) :=
    hA (i, z.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm)
      (mem_bondsIn.2 (mem_bondCells_of_mem_Bc hz))
  refine isGaugeChartAt_of_hasGaugeCharts h (U₀ := 1)
    (X := Form1.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0 ((C.spacing 0 : ℂ) • A))
    (.of_one ha fun i z hz hz' ↦ ?_) (fun i z hz ↦ ?_) hk
  · rw [SFBounds.ef_add_unit] at hz'
    refine le_of_eq_of_le ?_ (hb ⟨hz, hz'⟩).2
    have hL' : (C.L : ℝ) ^ c.1.1 * C.spacing 0 = C.spacing (P.oldOrder n) := by
      rw [show c.1.1 = P.oldOrder n from hc.1]
      exact (C.spacing_eq_pow_mul _).symm
    rw [Form1.cast_apply_eq, Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (C.spacing_pos 0).le, ← mul_assoc, ← hL']
    rfl
  · rw [Config.cast_apply_eq, (hb hz).1, expMul, moveC, Form1.cast_apply_eq, Pi.smul_apply,
      Pi.smul_apply, smul_smul]
    rfl

/-- **The data `μ(c) = I_c^*J(𝐔)` are covariant**, for a transformation with values in the
stabiliser of `𝔤ᶜ`. -/
theorem pairLiftData_gauge (hk : ∀ z, k z ∈ G.lieCStabilizer)
    {c : LBond outerSeq[h𝒳, hL, 𝔟].toSeqDom}
    (hc : c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟] →
      IsGaugeChartAt (U'.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0)
        (fun z ↦ k (z.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm)) c) :
    h𝒳.pairLiftData 𝔟 hL (U'.gauge k) c =
      Ad (SFCov.uC _ (fun z ↦ k (z.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm)) c)
        (h𝒳.pairLiftData 𝔟 hL U' c) := by
  classical
  by_cases h : c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟]
  · rw [pairLiftData, pairLiftData, Set.indicator_of_mem h, Set.indicator_of_mem h,
      Config.cast_gauge, current_gauge_of_mem_lieCStabilizer _ _ _ hk, Form1.cast_AdF1]
    exact (hc h).bondLiftAdjoint_gauge 𝔟.hG (hk _) _
  · rw [pairLiftData, pairLiftData, Set.indicator_of_notMem h, Set.indicator_of_notMem h, Ad,
      mul_zero, zero_mul]

/-- **The source is covariant** (Core `def:chain-fields`: "the construction commutes with gauge
transformations"; the proof of `lem:cut-source-size`): `𝔧(𝐔'^k, Ad_k 𝐉') = Ad_k 𝔧(𝐔', 𝐉')` at a
bond, for a transformation which preserves `𝔤ᶜ` within `M_c a_h` of the bond, if the averages below
the contributing bonds whose blocks contain the bond are in the charts of the group mean. -/
theorem pairSource_gauge_apply (he : 1 ≤ 𝔟.eMc) {x : Site C.size} {μ : Fin 4}
    (hk : ∀ z ∈ siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n), k z ∈ G.lieCStabilizer)
    (hc : ∀ c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟],
      x ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) →
        IsGaugeChartAt (U'.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0)
          (fun z ↦ k (z.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm)) c) :
    h𝒳.pairSource 𝔟 hL θ θ₁ (U'.gauge k) (AdF1 k J') μ x =
      Ad (k x) (h𝒳.pairSource 𝔟 hL θ θ₁ U' J' μ x) := by
  obtain ⟨v, hv, hvk⟩ := exists_forall_mem_lieCStabilizer_eqOn hk
  have hx : v x = k x := hvk x (subset_siteNbhd _ _ (mem_singleton_self x))
  have hn := h𝒳.four_mul_hS_add_four_le_nn 𝔟 hL
  have hcells {c : LBond outerSeq[h𝒳, hL, 𝔟].toSeqDom}
      (hc : (SeqDom.ef _ (x.cast (DomainSeq.size_eq_N0 _)), μ) ∈
        SeqDom.Bc _ c.1.1 c.1.2.1 c.1.2.2) :
      x ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) := by
    simpa using (mem_bondCells_of_mem_Bc hc).1
  -- the charts for the transformation `v`, which preserves `𝔤ᶜ` everywhere
  have hcv {c : LBond outerSeq[h𝒳, hL, 𝔟].toSeqDom}
      (h : c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟])
      (hxc : x ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)) :
      IsGaugeChartAt (U'.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0)
        (fun z ↦ v (z.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm)) c :=
    (hc c h hxc).congr hn (fun _ _ _ ↦ rfl) fun z hz ↦ (hvk _ (mem_siteNbhd.2
      ⟨x, mem_singleton_self x, (Nat.le_succ _).trans (dinf_add_one_le_of_mem_liftBonds he h hxc
        (DomainSeq.mem_bondCells_of_mem_blocks hz))⟩)).symm
  have hQ := QseqStar_gauge_apply (S := outerSeq[h𝒳, hL, 𝔟].toSeqDom) hn
    (U := U'.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0)
    (u := fun z ↦ v (z.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm))
    (μ := fun c ↦ (θ₁ (DomainSeq.lbondCentre _ c) : ℂ) • h𝒳.pairLiftData 𝔟 hL U' c)
    (i := μ) (x := x.cast (DomainSeq.size_eq_N0 _)) fun c h hxc ↦
      hcv (by_contra fun hc ↦ h (by
        rw [pairLiftData, Set.indicator_of_notMem hc, smul_zero])) (hcells hxc)
  rw [← hx, pairSource_apply_congr (U' := U'.gauge v) (J' := AdF1 v J') he
      (EqOnBondsIn.gauge (fun _ _ ↦ rfl) fun z hz ↦ (hvk z hz).symm) (by rw [AdF1, AdF1, hx]),
    pairSource, pairSource, Form1.cast_apply_eq, Form1.cast_apply_eq, cutSource, cutSource,
    Form1.cast_AdF1, Config.cast_gauge, Ad_add, Ad_smul, Ad_smul]
  rw [Site.cast_cast, Site.cast_rfl] at hQ
  refine congrArg₂ (· + ·) (by rw [AdF1, Site.cast_cast, Site.cast_rfl])
    (congrArg _ (Eq.trans (QseqStar_apply_congr_data fun c hxc ↦ ?_) hQ))
  rw [pairLiftData_gauge hv fun h ↦ hcv h (hcells hxc), Ad_smul]

/-! ### The source term of the field in the frame -/

variable (h𝒳 𝔟 hL) in
/-- **The pair `(𝐔, 𝐉)` is the transform by `k` of the pair `(𝐔', 𝐉')` where the source is formed**
(Core, the proof of `lem:cut-source-size`: `𝒫₂` is the transform of `𝒫'₂`), at the sites of a set
`V`: at a site of `V` within `9M_c a_h` of `𝒲₂`, beyond which the source vanishes. -/
structure IsSourceFrame (V : Finset (Site C.size)) (U : Config N C.size) (J : Form1 N C.size)
    (k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (U' : Config N C.size)
    (J' : Form1 N C.size) : Prop where
  /-- `𝐔 = 𝐔'^k` within `M_c a_h` of the site. -/
  config_eq : ∀ x ∈ V, x ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (9 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)) →
    EqOnBondsIn (siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)) U (U'.gauge k)
  /-- `𝐉 = Ad_k 𝐉'` at the bonds of the site. -/
  entry_eq : ∀ x ∈ V, x ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (9 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)) →
    ∀ μ, J μ x = Ad (k x) (J' μ x)
  /-- `Ad_k` maps `𝔤ᶜ` onto itself within `M_c a_h` of the site. -/
  mem_lieCStabilizer : ∀ x ∈ V,
    x ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (9 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)) →
      ∀ z ∈ siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n), k z ∈ G.lieCStabilizer
  /-- The averages below the contributing bonds are in the charts, for `𝐔'` and for `𝐔'^k`. -/
  chart : ∀ c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟], ∀ x ∈ V,
    x ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) →
      IsGaugeChartAt (U'.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0)
        (fun z ↦ k (z.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm)) c

omit [NeZero N] in
/-- A frame of the source on a set is one on every smaller set. -/
theorem IsSourceFrame.mono {V V' : Finset (Site C.size)}
    (h : h𝒳.IsSourceFrame 𝔟 hL V U J k U' J') (hV : V' ⊆ V) :
    h𝒳.IsSourceFrame 𝔟 hL V' U J k U' J' :=
  ⟨fun x hx ↦ h.config_eq x (hV hx), fun x hx ↦ h.entry_eq x (hV hx),
    fun x hx ↦ h.mem_lieCStabilizer x (hV hx), fun c hc x hx ↦ h.chart c hc x (hV hx)⟩

/-- **The source at the pair is `Ad_k 𝔧'`**, with `𝔧'` the source at the pair in the frame (Core,
the proof of `lem:cut-source-size`). -/
theorem IsSourceFrame.pairSource_apply {V : Finset (Site C.size)}
    (h : h𝒳.IsSourceFrame 𝔟 hL V U J k U' J') (hθ : ℓ.IsChainCut P 𝒳 𝔟.eMc θ θ₁)
    (he : 1 ≤ 𝔟.eMc) {x : Site C.size} (hx : x ∈ V) (μ : Fin 4) :
    h𝒳.pairSource 𝔟 hL θ θ₁ U J μ x = Ad (k x) (h𝒳.pairSource 𝔟 hL θ θ₁ U' J' μ x) := by
  by_cases h9 : x ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (9 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n))
  · rw [← pairSource_gauge_apply he (h.mem_lieCStabilizer x hx h9)
      fun c hc hxc ↦ h.chart c hc x hx hxc]
    exact pairSource_apply_congr he (h.config_eq x hx h9) (h.entry_eq x hx h9 μ)
  · rw [pairSource_apply_eq_zero hθ he h9, pairSource_apply_eq_zero hθ he h9, Ad, mul_zero,
      zero_mul]

variable {e R : ℕ} {he' : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he' R} {hG : G.LieInput}
  {κ : ℝ} {E : ParameterFamilies D.toSeqDom hG C.eM n κ} {A₀ B : Finset (C.pi n ℓ.ord_le).Idx}
  {s : (C.pi n ℓ.ord_le).Idx → ℂ} {F : PairFrame N C.size}

/-- **The source term of the third field is `G̃(s₁)𝔧'` in the frame** (Core, the proof of
`lem:cut-source-size`: `𝔣' = G̃(s₁)𝔧'`), when the source is formed at the pair of a frame on the
cubes of the field.  If the source has the frame `k` and the field the frame `F`, the operator
`G̃(s₁)` at the quadruple of `F` is applied to `Ad_{F⁻¹k} 𝔧'`. -/
theorem IsSourceFrame.cubeForce_pairSource
    (h : h𝒳.IsSourceFrame 𝔟 hL ((C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes A₀ s))
      U J k U' J') (hF : D.IsCubeFieldDefined E A₀ s F B) (hθ : ℓ.IsChainCut P 𝒳 𝔟.eMc θ θ₁)
    (he : 1 ≤ 𝔟.eMc) :
    DomainSeq.cubeForce D E A₀ s F (h𝒳.pairSource 𝔟 hL θ θ₁ U J) =
      (E.force (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s))
        (D.torusParameters s) (F.toQuad D) (Form1.cast D.size_eq_N0
          (AdF1 (F.gauge⁻¹ * k) (h𝒳.pairSource 𝔟 hL θ θ₁ U' J')))).val := by
  refine congrArg Subtype.val (ParameterFamilies.force_congr hF.isDefinedAt hF.isDefinedAt
    ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)
    fun μ x hx ↦ ?_)
  replace hx : x.cast D.size_eq_N0.symm ∈
      (C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes A₀ s) := by
    rw [ParameterFamilies.region, ← D.torusRegion_fieldCubes] at hx
    exact D.ef_mem_torusRegion.1 hx
  rw [AdF1, Form1.cast_apply_eq, Form1.cast_apply_eq, h.pairSource_apply hθ he hx, AdF1,
    Pi.mul_apply, Ad_mul]
  rfl

/-- **The source term of the third field is `G̃(s₁)𝔧'`** at the pair of the frame of the field. -/
theorem IsSourceFrame.cubeForce_pairSource_self
    (h : h𝒳.IsSourceFrame 𝔟 hL ((C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes A₀ s))
      U J F.gauge U' J') (hF : D.IsCubeFieldDefined E A₀ s F B)
    (hθ : ℓ.IsChainCut P 𝒳 𝔟.eMc θ θ₁) (he : 1 ≤ 𝔟.eMc) :
    DomainSeq.cubeForce D E A₀ s F (h𝒳.pairSource 𝔟 hL θ θ₁ U J) =
      (E.force (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s))
        (D.torusParameters s) (F.toQuad D)
          (Form1.cast D.size_eq_N0 (h𝒳.pairSource 𝔟 hL θ θ₁ U' J'))).val := by
  rw [h.cubeForce_pairSource hF hθ he, inv_mul_cancel]
  congr 3
  funext μ x
  rw [AdF1, Pi.one_apply, Ad_one]

end AreSmallOld

end Label

end CoreLean.WilsonLoop
