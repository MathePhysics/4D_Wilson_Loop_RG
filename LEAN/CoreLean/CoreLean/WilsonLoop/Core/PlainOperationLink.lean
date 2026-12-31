module

public import CoreLean.WilsonLoop.Core.ArgumentGaugeBoundary
public import CoreLean.WilsonLoop.Core.ChainSecondConfig
public import CoreLean.WilsonLoop.Core.ChainFirstHolomorphic

/-!
# The factors of an operation link

Core, `eq:link`, `lem:argument-gauge` and `lem:anchor-reaction`. The
factor of the gauged move at a boundary point uses the axial
normalisation on the given block. The collar transformation is evaluated
at the actual site, including on a refined block.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex RetainedSmallField RetainedVariational
  RetainedGauge RetainedGaugedBound RetainedAxialRepresentative RetainedInteriorParentChain
  MultiscaleAverages BlockPaths LatticePaths AxialReference PairConcrete AverageHolo
  SmallFieldBlocks

variable {N : ℕ} {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  [NeZero R] [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}
  {w h₀ υ g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {x : Site S.size}

/-- Changing the normalisation on an actual outer datum of `eq:link-data`.
Both endpoint factors of the base transport survive at a finer reading
scale. At zero field the left hand side is the average of the argument. -/
theorem DomainSeq.plainLink_normalised_data [NeZero N] (D : DomainSeq S e he R)
    (V : ComplexData N S) (H : Form1 N S.size) (W : Config N S.size)
    {i : ℕ} (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)} (hb : b ∉ D.layerBonds i hi) :
    let u := fun x : Site S.size ↦ blockChainTransport D.toSeqDom (W.cast D.size_eq_N0)
      (x.cast D.size_eq_N0)
    let x := (S.cells i hi).centre b.2
    let y := (S.cells i hi).centre (b.2 + unit _ b.1)
    let g := u * D.moveGauge H W
    u x * D.linkData V H W i b.1 b.2 * (u y)⁻¹ =
      S.complexAverage i hi ((moveC W ((S.spacing 0 : ℂ) • H)).gauge g) b.1 b.2 := by
  intro u x y g
  rw [D.linkData_of_notMem hi hb, D.gaugedMove_eq_gauge, show g = u * D.moveGauge H W from rfl,
    ← Config.gauge_gauge, Scales.complexAverage_gauge hi _ u]
  rfl

namespace LocalisedSetting

variable (𝔖) in
/-- The product of the four factors in `IsChainLink.link`. -/
def plainLinkGauge (w h₀ υ g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (x : Site S.size) : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  let y := bc 𝔖.D'.toDomSeq x
  w y * h₀ y * υ y * (g x)⁻¹

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {ν : FlowNumbers} {n : ℕ}
  {Y₀ : Finset (Site S.size)} {ϑcol ϑf ϑ Cl Cfl cg τ₀ s t : ℝ}
  {Cβ : ℝ → ℝ} {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S}
  {χ : Site S.size → ℝ} {J : LinkArgument N S} {A F : Form1 N S.size}
  {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S}

/-- Away from boundary ends only the factor of the preceding frame
and the inverse collar transformation remain. -/
theorem IsChainLink.plainLink_interior
    (h : 𝔖.IsChainLink n Y₀ hr hG ν ϑcol ϑf ϑ Cl U Z χ τ₀ s J A E υ)
    (hx : x ∈ 𝔖.Y) (hc : bc 𝔖.D'.toDomSeq x = x)
    (hi : ∀ i hi, ∀ b ∈ 𝔖.boundaryBonds n Y₀ i hi,
      (S.cells i hi).centre b.2 ≠ x ∧ (S.cells i hi).centre (b.2 + unit _ b.1) ≠ x) :
    𝔖.plainLinkGauge w h₀ υ g x = w x * h₀ x * (g x)⁻¹ := by
  have he := h.factor_eq_one x hx (by rw [hc]; exact hi)
  unfold plainLinkGauge
  rw [hc] at he
  simp only [hc, he, mul_one]

/-- The bound of `eq:flow` at a determining point from the original
four sources of the link. This uses the normalisation of the base
at the point and does not require a bound for its gauge on the block. -/
theorem IsChainLink.plainFlow_sources
    (h : 𝔖.IsChainLink n Y₀ hr hG ν ϑcol ϑf ϑ Cl U Z χ τ₀ s J A E υ)
    (hf : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ ⟨J.toFlowBase, A, E⟩ F g)
    (hcg : 0 ≤ cg) (hx : x ∈ 𝔖.Y) (hc : bc 𝔖.D'.toDomSeq x = x)
    {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ z ∈ 𝔖.Y, bc 𝔖.D'.toDomSeq z = x →
      𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.fluctuation z +
      𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.inner z +
      Cl * 𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer z +
      𝔖.dataNorm ν.rate J.exponent z ≤ B) :
    ‖(g x).val - 1‖ ≤ 2 * cg * B := by
  have hbase : J.gauge x = 1 := by
    have hh := h.isFlowArgument.isFlowBase.gauge_bc x hx
    rw [hc] at hh
    exact hh
  have H := hf.norm_gauge_sub_one_le x hx (2 * B) (fun z hz he ↦ by
    rw [hc] at he
    exact (add_le_add (h.weightedUnitNorm_le z hz) (h.dataNorm_le z hz)).trans
      (by linarith only [hs z hz he]))
  change ‖(g x * (J.gauge x)⁻¹).val - 1‖ ≤ _ at H
  rw [hbase, inv_one, mul_one, hc] at H
  exact H.trans ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hcg
    ((div_le_one (𝔖.D.spacingAt_pos _)).2 (𝔖.spacingAt_le _))) (by positivity)).trans_eq
      (by ring))

/-- For the plain chain all three additional sources vanish. At an
anchor apply the radii of the argument in the first setting. The transfer
of the incoming source uses `plainSource_transfer` with zero remainder. -/
theorem IsChainLink.plainFlow_anchor
    (h : 𝔖.IsChainLink n Y₀ hr hG ν ϑcol ϑf ϑ Cl U Z χ τ₀ s J A E υ)
    (hf : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ ⟨J.toFlowBase, A, E⟩ F g)
    (hi : J.inner = 0) (ho : J.outer = 0) (he : J.exponent = fun _ _ _ ↦ 0)
    (hcg : 0 ≤ cg) (hx : x ∈ 𝔖.Y) (hc : bc 𝔖.D'.toDomSeq x = x)
    {e₃ e₀ R₃ R₀ : ℕ} {he₃ : e₃ ≤ S.mT} {he₀ : e₀ ≤ S.mT}
    [NeZero R₃] [NeZero R₀] {𝔗 : LocalisedSetting he₃ R₃ he₀ R₀}
    {V : Config N S.size} {𝔄 : Form1 N S.size} {M : ℝ} (hM : 0 ≤ M)
    (hpass : ∀ z ∈ 𝔖.Y, bc 𝔖.D'.toDomSeq z = x →
      𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.fluctuation z ≤
        M * 𝔗.weightedUnitNorm ν.rate V 𝔄 z)
    {K c B d D : ℝ} {ρ : ℕ → ℝ} {m : ℕ}
    (hδ : 0 < ν.rate) (hK : 0 < K) (hc' : 0 < c) (hB : 0 < B)
    (hρ : ∀ i, 0 ≤ ρ i) (hmono : ∀ i ≤ m, ρ i ≤ ρ m) (hgr : RadiusGrowth ρ)
    (hrm : Real.log 4 ≤ ν.rate / 4 * (R₃ * (S.L : ℝ) ^ e₃))
    (hd : ∀ z ∈ 𝔖.Y, bc 𝔖.D'.toDomSeq z = x → 𝔗.D.toDomSeq.sc z = m ∧ 𝔗.D.siteDist x z ≤ d)
    (hD : Real.log (2048 * B * K / c) ≤ ν.rate / 4 * (D - d))
    (hA : ∀ z ∈ 𝔗.plusSites, let j := 𝔗.D.toDomSeq.sc z
      unitNorm V 𝔄 (𝔗.D.spacingAt z) z ≤ B * 2⁻¹ ^ (n - j) * ρ j)
    (hnear : ∀ z ∈ 𝔗.plusSites, 𝔗.D.siteDist x z < D →
      unitNorm V 𝔄 (𝔗.D.spacingAt z) z ≤
        1 / (64 * K) * (c * ρ m) * 4⁻¹ ^ (n - m)) :
    ‖(g x).val - 1‖ ≤ 2 * cg * (M * (1 / 32 * (c * ρ m) * 2⁻¹ ^ (n - m) / K)) := by
  have := hρ m
  refine h.plainFlow_sources hf hcg hx hc (by positivity) ?_
  intro z hz heq
  rw [hi, ho, he, ← unitNormOn_plusSites (c := (0 : Form1 N S.size)), unitNormOn_zero,
    unitNormOn_zero, dataNorm_zero, mul_zero, add_zero, add_zero, add_zero]
  refine (hpass z hz heq).trans (mul_le_mul_of_nonneg_left ?_ hM)
  obtain ⟨hsc, hd'⟩ := hd z hz heq
  have hq := anchorReaction_sources (𝔖 := 𝔗) (T := ∅) (KZ := 0) (ε := 0) (t := 0)
    hδ hK hc' hB hρ hmono hgr hrm hsc hd' hD hA hnear (by simp)
    (f := 𝔗.weightedUnitNorm ν.rate V 𝔄 z) (by
      intro l _
      rw [zero_mul, add_zero]
      refine (weightedUnitNorm_le_iff weightedUnitNorm_nonneg).2 fun y hy ↦ ?_
      refine le_trans ?_ (le_weightedUnitNorm hy)
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
        (unitNorm_nonneg (𝔗.D.spacingAt_pos _).le)
      linarith only [mul_nonneg hδ.le (𝔗.D'.siteDist_nonneg z y)])
  rw [mul_zero, zero_mul, zero_mul, add_zero] at hq
  exact (le_div_iff₀' hK).2 hq

/-- The anchor clause of `lem:anchor-reaction` for the plain frame.
The preceding product is the value of `plainLink_product` at the anchor.
Each of the three errors is bounded using `plainFlow_anchor`. -/
theorem IsChainLink.plainAnchorReaction
    (h : 𝔖.IsChainLink n Y₀ hr hG ν ϑcol ϑf ϑ Cl U Z χ τ₀ s J A E υ)
    (hx : x ∈ 𝔖.Y) (hc : bc 𝔖.D'.toDomSeq x = x)
    (hi : ∀ i hi, ∀ b ∈ 𝔖.boundaryBonds n Y₀ i hi,
      (S.cells i hi).centre b.2 ≠ x ∧ (S.cells i hi).centre (b.2 + unit _ b.1) ≠ x)
    {g₃ g₂ : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hh : w x * h₀ x = g₃⁻¹ * g₂⁻¹)
    {K M θ : ℝ} {m : ℕ} (hK : 0 < K) (ht : θ ∈ Set.Icc (0 : ℝ) 1)
    (hnum : 16 * cg * M ≤ K) :
    let b := 1 / 32 * θ * 2⁻¹ ^ (n - m)
    let ε := 2 * cg * (M * (b / K))
    ‖g₃.val - 1‖ ≤ ε → ‖g₂.val - 1‖ ≤ ε → ‖(g x).val - 1‖ ≤ ε →
    AnchorBound (𝔖.plainLinkGauge w h₀ υ g x) b := by
  intro b ε h₃ h₂ h₁
  have hθ := ht.1
  have hb : b ≤ 1 / 32 := by
    unfold b
    exact (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans (by linarith only [ht.2])
  have he : 8 * ε ≤ b := by
    have hb₀ : 0 ≤ b := by unfold b; positivity
    unfold ε
    calc _ = 16 * cg * M * (b / K) := by ring
      _ ≤ K * (b / K) := mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = b := mul_div_cancel₀ _ hK.ne'
  rw [h.plainLink_interior hx hc hi, hh]
  simpa only [add_zero] using anchorReaction (Θ := θ) (a := n - m) (E := 0)
    (by linarith only [hb, he]) h₃ h₂ h₁ (by rw [add_zero]; exact he)

omit [NeZero N] [NeZero R'] in
/-- At a refined boundary centre the product in `eq:link` has the factor
needed by `argumentGauge_boundary` precisely when the chosen end factor
is the axial normalisation of the principal transformation. -/
theorem plainLink_boundary_iff (hx : bc 𝔖.D'.toDomSeq x = x)
    {g₃ g₂ : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hh : w x * h₀ x = g₃⁻¹ * g₂⁻¹)
    (W : Config N S.size) (H : Form1 N S.size) :
    let u := blockChainTransport 𝔖.D.toSeqDom (W.cast 𝔖.D.size_eq_N0)
    𝔖.plainLinkGauge w h₀ υ g x =
      g₃⁻¹ * g₂⁻¹ * (u (x.cast 𝔖.D.size_eq_N0) * 𝔖.D.moveGauge H W x) * (g x)⁻¹ ↔
    υ x = u (x.cast 𝔖.D.size_eq_N0) * 𝔖.D.moveGauge H W x := by
  intro u
  simp only [plainLinkGauge, hx, hh, mul_left_cancel_iff, mul_right_cancel_iff]

omit [NeZero R'] in
/-- The end factor prescribed in the proof of `lem:chain-link`, after
`eq:link-move`, with the base transport restored. -/
theorem plainLink_boundary (hx : bc 𝔖.D'.toDomSeq x = x)
    {g₃ g₂ : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hh : w x * h₀ x = g₃⁻¹ * g₂⁻¹)
    (V W : Config N S.size) (H : Form1 N S.size) (p : BPt 𝔖.D.toSeqDom) :
    let D := 𝔖.D
    let X := x.cast D.size_eq_N0
    let y := crd D.toSeqDom 0 p.val.2
    let u := blockChainTransport D.toSeqDom (V.cast D.size_eq_N0)
    let v := blockChainTransport D.toSeqDom (W.cast D.size_eq_N0)
    let W' := moveC (W.cast D.size_eq_N0) (aC D.toSeqDom • Form1.cast D.size_eq_N0 H)
    let q := principalAdmissibleTransformation D.toSeqDom .mean (W.cast D.size_eq_N0) W'
    let a := fun z : Site S.size ↦ v (z.cast D.size_eq_N0) * D.moveGauge H W z
    D.toSeqDom.ef X ∈ D.toSeqDom.Δy p.val →
    D.toSeqDom.ef y ∈ D.toSeqDom.Δy p.val →
    AdBound ((u X)⁻¹ * u y) 2 →
    ∀ ε : ℝ, ε ≤ 1 / 256 → ‖g₃.val - 1‖ ≤ ε → ‖g₂.val - 1‖ ≤ ε →
    ‖(g x).val - 1‖ ≤ ε → ‖(q y).val - 1‖ ≤ ε →
    (∀ z, D.toSeqDom.ef z ∈ D.toSeqDom.Δy p.val →
      ‖(principalAdmissibleTransformation D.toSeqDom .mean (V.cast D.size_eq_N0) W' z).val - 1‖
        ≤ ε) →
    AnchorBound ((u X)⁻¹ * 𝔖.plainLinkGauge w h₀ a g x) (64 * ε) := by
  intro D X y u v W' q a hX hy had ε hs h₃ h₂ h₁ hqy hq
  have hn := argumentGauge_normalised (W.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 H) p
  have he := (plainLink_boundary_iff (υ := a) (g := g) hx hh W H).2 rfl
  exact argumentGauge_boundary (p := p) (x := X) (y := y) (a := v * q) (W := W')
    (U := V.cast D.size_eq_N0) (u := u) (g₃ := g₃) (g₂ := g₂) (g₁ := g x)
    (k := fun _ ↦ 𝔖.plainLinkGauge w h₀ a g x) hX hy
    (FollowsParents.argument p (V.cast D.size_eq_N0)) hn.1 (blockChainTransport_det_one _ _ _)
    had he hs h₃ h₂ h₁
    ((congrArg (fun l ↦ ‖l.val - 1‖) hn.2.1).trans_le hqy) hq

end LocalisedSetting

namespace Label.AreSmallOld

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- The two incoming factors in `lem:argument-gauge` for the actual maps
`firstTransform` and `secondGauge`. The points are interior to both
domains, so the two boundary factors are one by `IsChainLink.factor_eq_one`. -/
theorem plainLink_product (Y₃ Y₂ : Finset (C.pi n ℓ.ord_le).Idx)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G)
    (𝒜₃ 𝒜₂ : LinkArgument N C.toScales → Form1 N C.size)
    (E₃ E₂ : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales)
    (υ₃ υ₂ : LinkArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (g₃ g₂ : FlowArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (B : FlowBase N C.toScales) (𝔄 H₃ : Form1 N C.size) (J : LinkArgument N C.toScales)
    (v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (U : Config N C.size)
    {y : Site C.size} (hy : y ∉ ℓ.treatedRegion 𝒳) :
    let D₃ := h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)
    let D₂ := h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)
    let k₃ := h𝒳.firstTransform hL 𝔫 R s Y₃ z 𝒜₃ E₃ υ₃ g₃ B 𝔄 H₃
    let h := ℓ.secondTransform P.toOperationParams 𝒳 (ℓ.referenceTransform P 𝒳 𝔫 R s z U) k₃ v
    y ∈ D₃.Y → bc D₃.D'.toDomSeq y = y → bc D₂.D'.toDomSeq y = y →
    υ₃ (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 H₃) y = 1 → υ₂ J y = 1 →
    h𝒳.secondGauge hL 𝔫 Y₂ 𝒜₂ E₂ υ₂ g₂ J h y =
      (g₃ (ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜₃ E₃ B 𝔄 H₃) y)⁻¹ *
      (g₂ ⟨J.toFlowBase, 𝒜₂ J, E₂ J⟩ y)⁻¹ := by
  intro D₃ D₂ k₃ h hyY hb₃ hb₂ hv₃ hv₂
  have hred : y ∉ ℓ.chainReducedRegion P.toOperationParams 𝒳 := fun h ↦
    hy (h𝒳.treatedBoxRegion_subset_treatedRegion
      (h𝒳.chainReducedRegion_subset_treatedBoxRegion h))
  have hout : ∀ X ∈ 𝒳, y ∉ (C.pi n ℓ.ord_le).unionSites X :=
    fun X hX h ↦ hy (unionSites_subset_treatedRegion hX h)
  unfold secondGauge
  rw [hb₂, hv₂, mul_one]
  unfold h secondTransform
  rw [ite_eq_right hred, referenceTransform, glueTransform_of_notMem hout, one_mul]
  unfold k₃
  rw [firstTransform_of_mem hyY, hb₃, hv₃, boxTransform, glueTransform_of_notMem hout, one_mul, one_mul]

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
