module

public import CoreLean.GridGoodReal
public import CoreLean.LAStepCut
public import CoreLean.LAStepGridRep
public import CoreLean.LocalisedActionStatement
public import CoreLean.StepActDet
public import CoreLean.StepActGridSet
public import CoreLean.StepActRep
public import CoreLean.StepFluct
public import CoreLean.StepGridCov
public import CoreLean.StepNewTermsGrid
public import CoreLean.StepPermCov
public import CoreLean.WilsonLoop.Core.OldTermData

/-!
# The determinant and Jacobian in corresponding regions

For [WL] `lem:zero-coupling-family` and Supplement `S-lem:zero-order-family`, retain just the
two terms of Core `lem:pair-terms` in `eq:step-family`.  They depend on neither the old terms, the
coupling nor the cut-off, so that these are arbitrary, and may differ, on the two sides.

## Main definitions

* `FluctStep.zeroE`: the family of order zero.
* `StepCouplings.withoutTerms`, `FluctStep.withCouplings`: the step without old terms.
* `FluctStep.ZeroRegion`: the agreement in a region.  It gives membership of the transported pair,
  equality of the domain sums and equality at every point, and includes unsigned permutations at
  real pairs.

## Main statements

* `FluctStep.sum_zeroE_domain`: the sum of the family over the points of a polymer.
* `zero_region`: the agreement in a region holds below thresholds which are chosen before the
  setting.

## Implementation notes

Upstream's comparison of two steps under a grid map (`StepMap`, `activity_locality`,
`StepMap.det_map`) asks that the couplings, the cut-offs and the potentials correspond.  We apply it
to the two steps without old terms, with one coupling and one cut-off, whose terms of order zero are
the same.

## References

* [WL] `lem:zero-coupling-family`, Supplement `S-lem:zero-order-family`.
* Core `lem:pair-terms`, `eq:step-family`, `eq:step-family-region`, `prop:activity-locality`.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity
  MultiscaleAverages RetainedGauge RetainedUnit SequenceOperators CompressedInverse
  ConcretePairing RetainedSmallField LatticePaths ActStep Contracted Contracted.Grid
  RetainedVariational GridMaps BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N]
variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
  {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
  {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
  {𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀} {X : FluctStep 𝔫 𝒢 𝒞} {X' : FluctStep 𝔫 𝒢' 𝒞'}

/-- The family of order zero of [WL] `lem:zero-coupling-family`, divided equally among
the points of the domain at scale `n + 1`. -/
def FluctStep.zeroE (X : FluctStep 𝔫 𝒢 𝒞) (Br : ℝ) (hBr : 1 ≤ Br) :
    TermFamily (N := N) 𝒢.S := fun Z q _ ↦
  (((𝒢.S.TL (n + 1) ∩ Z).ncard : ℝ) : ℂ)⁻¹ * (X.Ed Br hBr Z q + X.Zd Br hBr Z q)

/-- Summing over the points of a polymer cancels the divisor in [WL]
`lem:zero-coupling-family`. -/
lemma FluctStep.sum_zeroE_domain (X : FluctStep 𝔫 𝒢 𝒞) {Br : ℝ} (hBr : 1 ≤ Br)
    {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hWc : (scaleGrid 𝒢.S (n + 1)).Conn W)
    (q : PairOn (N := N) 𝒢.S (X.gs W)) :
    ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1) ∩ X.gs W), X.zeroE Br hBr (X.gs W) q z =
      X.Ed Br hBr (X.gs W) q + X.Zd Br hBr (X.gs W) q := by
  have hfin := (𝒢.S.finite_TL 𝒢.step.lt_k).inter_of_left (X.gs W)
  have hne : (𝒢.S.TL (n + 1) ∩ X.gs W).Nonempty := by
    obtain ⟨c, hc⟩ := hWc.nonempty
    exact ⟨_, refSite_mem_TL 𝒢.S (n + 1) c, mem_iUnion₂.2 ⟨c, hc, refSite_mem_cell 𝒢.S (n + 1) c⟩⟩
  have h0 : (((𝒢.S.TL (n + 1) ∩ X.gs W).ncard : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Nat.cast_ne_zero.2 ((ncard_pos hfin).2 hne).ne')
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  unfold FluctStep.zeroE
  rw [Finset.sum_const, ← ncard_eq_toFinset_card _ hfin, nsmul_eq_mul, ← mul_assoc,
    ← Complex.ofReal_natCast, mul_inv_cancel₀ h0, one_mul]

/-! ### The step without old terms -/

/-- **The couplings without old terms** (Core `def:old-terms`, `def:reference-coefficient`): the
families are the zero families on the whole spaces (`RegularTerms.zero`), the coefficients are `0`,
and the coupling is any `g > 0`. -/
def _root_.CoreLean.RetainedUnit.StepCouplings.withoutTerms (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀)
    (hsimple : SimpleLie hG) (hCt : 0 ≤ ρ.Ct) (hCs : 0 ≤ ρ.Cs) (hE₀ : 0 ≤ E₀) {g : ℝ}
    (hg : 0 < g) : StepCouplings ρ 𝒢 α₀ α₁ E₀ where
  g := g
  g_pos := hg
  T _ := (RegularTerms.zero hE₀).toOldFamily
  β _ := 0
  ℓr := 𝒞.ℓr
  ℓr_ge := 𝒞.ℓr_ge
  ref j h1 hj hjk :=
    let ⟨c, hc⟩ := 𝒞.ref j h1 hj hjk
    ⟨c, by
      rw [zero_div]
      exact isRefCoefficient_zero hsimple 𝒢.Q hjk c hCt hCs hE₀ _ rfl hc.1⟩

/-- The couplings without old terms have full families of old terms. -/
theorem _root_.CoreLean.RetainedUnit.StepCouplings.withoutTerms_isFull
    (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hsimple : SimpleLie hG) (hCt : 0 ≤ ρ.Ct) (hCs : 0 ≤ ρ.Cs)
    (hE₀ : 0 ≤ E₀) {g : ℝ} (hg : 0 < g) :
    ∀ j, ((𝒞.withoutTerms hsimple hCt hCs hE₀ hg).T j).IsFull :=
  fun _ ↦ RegularTerms.isFull _

/-- The cut-off of one bond at all the bonds of a second lattice. -/
def StepCut.const {Bn : Type*} {εf : ℝ} (c : StepCut Bn εf) (b : Bn) (Bn' : Type*) :
    StepCut Bn' εf where
  χ _ := c.χ b
  meas _ := c.meas b
  nonneg _ := c.nonneg b
  le_one _ := c.le_one b
  one _ := c.one b
  zero _ := c.zero b

/-- **The same step for other couplings and another cut-off**: they enter only through the
condition `e^{-(ε^f/g)²/C₁₁} ≤ ε^f` on the coupling and through the background gauge field being an
argument of the new old terms. Upstream's `FluctStep.withC` is the case of the same coupling and
cut-off. -/
def FluctStep.withCouplings (X : FluctStep 𝔫 𝒢 𝒞) (𝒞₁ : StepCouplings ρ 𝒢 α₀ α₁ E₀)
    (hb : BgArgs 𝒢.OD 𝒞₁.T 𝒢.D.U) (c : StepCut (Bd 𝒢.S n) 𝔫.εf)
    (h : Real.exp (-(𝔫.εf / 𝒞₁.g) ^ (2 : ℕ) / c11n 𝔫.cA E₀ κ 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM)
      𝔫.C₁₀ 𝔫.q) ≤ 𝔫.εf) : FluctStep 𝔫 𝒢 𝒞₁ :=
  { X with
    thr₂ := h
    cut := c
    bgArgs := hb }

/-- The averages of the configuration of a real pair of the space of `Z` are good on every set of
sites of a part of `Z`: the hypothesis of Core `prop:activity-locality` and `lem:pair-terms`(iii) on
the pairs, if the directions are permuted. -/
private lemma sgoodCOn_of_pairReal (X : FluctStep 𝔫 𝒢 𝒞) (hGc : IsClosed G.mats) (hN : 1 ≤ N)
    (hh : 1 ≤ hS R₀) (hM : 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM)
    (hγ : 𝔫.γ ≤ (sgoodCOn_of_plaq G hGc hN (hS R₀) hh).choose)
    {Br : ℝ} (hBr : 1 ≤ Br) {a₀ a₁ : ℝ} (hR : X.SpaceRadii Br a₀ a₁)
    {Z : Set 𝒢.Tr} {q : PairOn (N := N) 𝒢.S Z}
    (hq : q ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁) (hqr : 𝒢.PairReal q) :
    ∀ Y ⊆ Z, ∀ Xr ⊆ RetainedSmallField.fineSet 𝒢.S Y, ∀ x,
      SGoodCOn (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) Xr
        (pairConfig 𝒢.S (restrictPairTo 𝒢.S Z Y q)) x
        ((walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC).toDomSeq.sc x + 1) := by
  intro Y hY Xr hXr x
  have HP := (sgoodCOn_of_plaq G hGc hN (hS R₀) hh).choose_spec.2
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  have ha0 : a₀ ≤ 𝔫.γ := by
    have h1 := (hR.le_gamma hBr).2
    have h3 : a₀ ≤ Br * a₀ := le_mul_of_one_le_left hR.pos₀.le hBr
    linarith only [h1, h3, hR.pos₀, hR.pos₁]
  have hShS : hS 𝒢.S = hS R₀ := by change (𝒢.S.L - 1) / 2 = (R₀.L - 1) / 2; rw [𝒢.L_eq]
  have hmT2 : 2 ≤ 𝒢.S.mT := by
    have hM' : 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM := by
      rw [𝒢.L_eq, 𝒢.mM_eq, 𝒢.numbers.mc_eq]
      exact hM
    exact (StepMap.two_le_mM hM').trans 𝒢.S.mM_le
  obtain ⟨U, A', hrep⟩ := hq
  refine HP (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hShS (level_size_all 𝒢.S hmT2) hj
    (supportedConfigValue_isGField 𝒢.S G _ _ (pairReal_restrict hqr).1) hR.pos₀.le (ha0.trans hγ)
    (fun μ ν x h1 h2 h3 h4 ↦ ?_) x _
    (Nat.succ_le_succ ((walkSeq_sc_le 𝒢.S 𝔫.mw X.hmw X.hC x).trans (Nat.le_succ n)))
  by_cases hμν : μ = ν
  · subst hμν
    refine (le_of_eq ((congrArg (fun M : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ hs ((M : Matrix (Fin N)
      (Fin N) ℂ) - 1))
      (LatticePaths.plaq_self _ _)).trans (by rw [Units.val_one, sub_self,
        CoreLean.SupportCont.hs_zero]))).trans ?_
    have := hR.pos₀.le
    positivity
  · refine ((hrep.restrict hY hj).plaq_bound μ ν x hμν ⟨hXr h1, hXr h2, hXr h3, hXr h4⟩).trans
      (le_of_eq ?_)
    congr 1
    have ha := a0_pos 𝒢.S
    change (a0 𝒢.S / sp 𝒢.S.L 𝒢.S.k (n + 1)) ^ 2 = (((𝒢.S.L : ℝ) ^ 2)⁻¹) ^ (n + 1)
    rw [WalkFamilies.sp_eq_a0 (n + 1), div_mul_cancel_right₀ ha.ne', inv_pow, inv_pow, ← pow_mul,
      ← pow_mul, mul_comm]

/-! ### The agreement in a region -/

/-- Core `eq:step-family-region` for the order-zero family, including unsigned permutations
at real pairs. The target only has to be a union of cubes in the second region. -/
def FluctStep.ZeroRegion (X : FluctStep 𝔫 𝒢 𝒞) : Prop :=
  ∀ {𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
    {𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀} (X' : FluctStep 𝔫 𝒢' 𝒞'),
    𝒢'.Q.Br = 𝒢.Q.Br → ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → Z.Nonempty →
    ∀ (τ : GridMap 𝒢.S 𝒢'.S n (RetainedSmallField.fineSet 𝒢.S Z)) (Z' : Set 𝒢'.Tr),
      IsCubeUnion 𝒢'.S (gridSide 𝒢'.S (𝒢'.S.L ^ 𝒢'.S.mM) (n + 1)) Z' →
      Z' ⊆ 𝒢'.Λ → MapsOnto 𝒢 𝒢' τ Z Z' →
      ∀ q ∈ pairSpace₂ 𝒢.Q (n + 1) Z α₀ α₁, τ.σ = 1 ∨ 𝒢.PairReal q →
      ∀ q' : PairOn (N := N) 𝒢'.S Z', PairCorr 𝒢 𝒢' τ q q' →
        q' ∈ pairSpace₂ (𝒢'.Q.withBr 𝒢.Q.Br 𝒢.Q.one_le_Br) (n + 1) Z' α₀ α₁ ∧
        ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1) ∩ Z), X.zeroE 𝒢.Q.Br 𝒢.Q.one_le_Br Z q z =
          X'.Ed 𝒢.Q.Br 𝒢.Q.one_le_Br Z' q' + X'.Zd 𝒢.Q.Br 𝒢.Q.one_le_Br Z' q' ∧
        ∀ z z', X'.zeroE 𝒢.Q.Br 𝒢.Q.one_le_Br Z' q' z' = X.zeroE 𝒢.Q.Br 𝒢.Q.one_le_Br Z q z

/-- **Thresholds for the agreement in a region at order zero** (Core `lem:pair-terms`(iii),
`eq:step-family-region`; [WL] `lem:zero-coupling-family`).  The two terms of a step are those of the
step without old terms, to which upstream's `activity_locality` and `StepMap.det_map` apply.  The
potentials `𝒱` occur in upstream's `StepMap` only. -/
theorem zero_region {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hsimple : SimpleLie hG) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀)
    (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers}
      {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
      (_𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      0 ≤ ρ.Ct → 0 ≤ ρ.Cs → 𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb →
      2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      𝒢.Λ = univ → X.SpaceRadii 𝒢.Q.Br α₀ α₁ → X.ZeroRegion := by
  obtain ⟨c₀, hc₀, r, hr, H⟩ := det_terms hG hGc hconn hN R₀ hR₀
  obtain ⟨γ₁, hγ₁, H₁⟩ := activity_locality hG hGc hconn R₀ P₀ hP₀ hh hPG
  refine ⟨c₀, hc₀, _, lt_min (div_pos (Real.log_pos (by linarith only [hr.pos] :
    1 < 1 + r)) (by norm_num : (0 : ℝ) < 3)) (lt_min hγ₁
    (sgoodCOn_of_plaq G hGc hN (hS R₀) hh).choose_spec.1), ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 hCt hCs hc hγ hϱ hM hΛ hR
    𝒢' 𝒞' X' hQ Z hZ hZn τ Z' hZ' hZΛ' hon q hq hσ q' hqq
  obtain ⟨hγr, hγ⟩ := le_min_iff.mp hγ
  have hj := 𝒢.step.lt_k
  have hj' := 𝒢'.step.lt_k
  have hsub : Z ⊆ 𝒢.Λ := hΛ ▸ subset_univ _
  obtain ⟨W, hW, hWc, rfl⟩ : ∃ W : Finset (scaleGrid 𝒢.S (n + 1)).Idx,
      W ⊆ X.ΛF ∧ (scaleGrid 𝒢.S (n + 1)).Conn W ∧ Z = X.gs W := by
    have e := gset_cubesIn hj hZ.isCubeUnion
    exact ⟨_, (gset_subset_iff hj).1 (by rwa [e, X.gset_ΛF]), conn_cubesIn hj hZ hZn, e.symm⟩
  -- the two steps without old terms, with the coupling and a cut-off of the first
  let b₀ : Bd 𝒢.S n := (0, 0)
  let Y : FluctStep 𝔫 𝒢 (𝒞.withoutTerms hsimple hCt hCs X.hE 𝒞.g_pos) :=
    X.withCouplings _ (bgArgs_of_isFull _ (𝒞.withoutTerms_isFull _ _ _ _ _) _)
        (X.cut.const b₀ _) X.thr₂
  let Y' : FluctStep 𝔫 𝒢' (𝒞'.withoutTerms hsimple hCt hCs X.hE 𝒞.g_pos) :=
    X'.withCouplings _ (bgArgs_of_isFull _ (𝒞'.withoutTerms_isFull _ _ _ _ _) _) (X.cut.const b₀ _)
      (by rw [StepGrid.L_same 𝒢 𝒢', StepGrid.mM_same 𝒢 𝒢']; exact X.thr₂)
  let m : StepMap Y Y' 𝒱 W :=
    { sub := hW
      τ := τ
      sub' := fun x hx ↦ hZΛ' (hon.subset ⟨x, hx, rfl⟩)
      Br_eq := hQ
      g_eq := rfl
      cut := fun _ _ _ _ _ _ _ ↦ rfl
      pots := potsCorr_of_terms Y 𝒱 hW τ rfl (fun _ _ _ ↦ rfl) hQ
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ rfl }
  have himg : Y'.gs (m.im W) = Z' := by
    have hU := isCubeUnion_gset (S := 𝒢'.S) hj' (m.im W)
    have hmn : 𝒢'.S.mM + (n + 1) ≤ 𝒢'.S.mT + 𝒢'.S.k := by have := 𝒢'.S.mM_le; omega
    have h1 : RetainedSmallField.fineSet 𝒢'.S (Y'.gs (m.im W)) =
        RetainedSmallField.fineSet 𝒢'.S Z' := m.D.image_gfine.symm.trans hon
    exact (cubeUnion_sub hmn hU hZ' h1.subset).antisymm (cubeUnion_sub hmn hZ' hU h1.ge)
  revert q'
  rw [← himg]
  intro q' hqq
  have hBr := 𝒢.Q.one_le_Br
  have hRY : Y.SpaceRadii 𝒢.Q.Br α₀ α₁ :=
    ⟨hR.pos₀, hR.pos₁, hR.sum, hR.seven, hR.three, hR.five⟩
  have hRY' : Y'.SpaceRadii 𝒢.Q.Br α₀ α₁ :=
    ⟨hR.pos₀, hR.pos₁, by rw [StepGrid.L_same 𝒢 𝒢', StepGrid.mM_same 𝒢 𝒢']; exact hR.sum,
      hR.seven, hR.three, hR.five⟩
  -- the averages of a real pair are good
  have hgood := fun hqr ↦ sgoodCOn_of_pairReal Y hGc hN hh hM (le_min_iff.mp hγ).2 hBr hRY
    (Z := Y.gs W) hq hqr
  have hgood₁ : m.PairGood q := hσ.imp_right fun hqr ↦ ⟨hqr, fun V hV x _ ↦
    hgood hqr _ (gset_mono hV) _ (fun y hy ↦ (m.D.restr hV).W.inner_sub hy) x⟩
  have hself : restrictPairTo 𝒢.S (Y.gs W) (Y.gs W) q = q :=
    Prod.ext (funext fun b ↦ (restr_vals Subset.rfl q b).1)
      (funext fun b ↦ (restr_vals Subset.rfl q b).2)
  have hgood₂ : m.DetGood 𝒢.Q.Br hBr q := hσ.imp_right fun hqr x _ ↦
    hself ▸ hgood hqr _ Subset.rfl (m.ptGrid 𝒢.Q.Br hBr).grid.X (fun _ hy ↦ hy) x
  have hq' : q' ∈ pairSpace₂ (𝒢'.Q.withBr 𝒢.Q.Br hBr) (n + 1) (Y'.gs (m.im W)) α₀ α₁ := by
    obtain ⟨U, A', hrep⟩ := hq
    exact (H₁ Y Y' 𝒱 (le_min_iff.mp hγ).1 hϱ hM m hBr le_rfl hRY q U A' hrep
      (pairArgs_of_isFull _ (𝒞.withoutTerms_isFull _ _ _ _ _) _ _ _) q' hqq
      (fun _ _ _ _ ↦ pairArgs_of_isFull _ (𝒞'.withoutTerms_isFull _ _ _ _ _) _ _ _) hgood₁).1
  have hWd' := isLocDomain_gset hj' ((m.im_conn (Finset.Subset.refl W)).2 hWc)
  have hne : (Y'.gs (m.im W)).Nonempty := by
    obtain ⟨c, hc⟩ := hWc.nonempty.image (m.D.φ (n + 1))
    exact ⟨_, mem_iUnion₂.2 ⟨c, hc, refSite_mem_cell 𝒢'.S (n + 1) c⟩⟩
  obtain ⟨-, -, d₁, -⟩ := H Y hc hγr hBr hRY _ hsub hZ hZn
  obtain ⟨-, -, d₂, -⟩ := H Y' hc hγr hBr hRY' _ (himg.subset.trans hZΛ') hWd' hne
  obtain ⟨hE, hJ⟩ := m.det_map hGc hconn hBr hZ (Y.space_sub hBr hRY hr hγr _ hq)
    (Y'.space_sub hBr hRY' hr hγr _ hq') hqq hgood₂
  change _ ∧ ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1) ∩ Y.gs W), Y.zeroE 𝒢.Q.Br hBr (Y.gs W) q z =
    Y'.Ed 𝒢.Q.Br hBr (Y'.gs (m.im W)) q' + Y'.Zd 𝒢.Q.Br hBr (Y'.gs (m.im W)) q' ∧
    ∀ z z', Y'.zeroE 𝒢.Q.Br hBr (Y'.gs (m.im W)) q' z' = Y.zeroE 𝒢.Q.Br hBr (Y.gs W) q z
  refine ⟨hq', ?_, fun z z' ↦ ?_⟩
  · rw [Y.sum_zeroE_domain hBr hWc, d₁ q hq, d₂ q' hq', hE, hJ]
  · unfold FluctStep.zeroE
    rw [show (𝒢'.S.TL (n + 1) ∩ Y'.gs (m.im W)).ncard = (𝒢.S.TL (n + 1) ∩ Y.gs W).ncard
      from m.D.ncard_TL, d₁ q hq, d₂ q' hq', hE, hJ]

end CoreLean.WalkFamilies
