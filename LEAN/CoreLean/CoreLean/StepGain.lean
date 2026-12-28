module

public import CoreLean.StepLine
public import CoreLean.StepArgs
public import CoreLean.StepSymCov
public import CoreLean.StepSumCov
public import CoreLean.StepContH
public import CoreLean.PairSpaceGauge
public import CoreLean.OldFamilyMoves

/-! # The increment of the new terms by a second family

BALABAN_CORE.tex, `thm:collected-step`: the family `𝐄_g^{(n+1)}(X, ·, z) = N_X⁻¹(𝖤_c - 𝖤)(X; ·)`, the increment of the new terms of a step on the torus when
the second family is added to the old terms.

* `IsArgClass`: a class `𝔒` of pairs with gauge fields, at the scale `n + 1`, on which the terms are considered: its pairs are representatives of the space and
  their restrictions are arguments of the classes of the old terms.
* `gain`, `gain_eq`: the family `𝐄_g`; the terms of the determinant and of the Jacobian cancel.
* `gain_termsOn`: **`𝐄_g` is a family of regular terms on `𝔒`** (`def:derived-terms`), with the constant `ae^{-3κ}` and the rate `κ' - κ₂`. The bound is
  `Ep_schwarz`. For the covariance (iv) of the sum let `𝗌_s(W)` be the sum of the new terms of the old terms `𝐄 + s𝐄_c` at a minimal configuration `W`. The
  difference `𝗌_s(rW) - 𝗌_s(W)` is continuous in `s` and has its values in `2πiℤ` (`sum_exp_path`), and it vanishes at `s = 0`, the case of the first family
  alone. -/

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField LatticePaths
  ActStep Contracted Contracted.Grid RetainedVariational GridMaps

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

/-- The sum of the differences of two families. -/
theorem sum_regularSumAt_sub {S : SeqDom} {j : ℕ} (hj : j ≤ S.k) (E E' : TermFamily (N := N) S) (U : Config N (SequenceAverages.N0 S)) :
    ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j (fun X q z => E X q z - E' X q z) U z =
      ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j E U z -
        ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j E' U z := by
  refine Eq.trans (finsum_congr fun z => finsum_congr fun _ => ?_)
    (finsum_mem_sub_distrib (f := fun z => regularSumAt hG j E U z) (g := fun z => regularSumAt hG j E' U z) (S.finite_TL hj))
  exact finsum_mem_sub_distrib (s := {X | IsLocDomain S j X ∧ z ∈ X}) (f := fun X => E X (currentPair S hG X U) z)
    (g := fun X => E' X (currentPair S hG X U) z) ((locDomains_finite S hj).subset fun _ hX => hX.1)

/-- The sum of a family plus a multiple of another. -/
theorem sum_regularSumAt_add_mul {S : SeqDom} {j : ℕ} (hj : j ≤ S.k) (E E' : TermFamily (N := N) S) (a : ℂ) (U : Config N (SequenceAverages.N0 S)) :
    ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j (fun X q z => E X q z + a * E' X q z) U z =
      ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j E U z +
        a * ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j E' U z := by
  have hfin : ∀ z, {X | IsLocDomain S j X ∧ z ∈ X}.Finite := fun z => (locDomains_finite S hj).subset fun _ hX => hX.1
  have e : ∀ z, regularSumAt hG j (fun X q z => E X q z + a * E' X q z) U z = regularSumAt hG j E U z + a * regularSumAt hG j E' U z := fun z =>
    (finsum_mem_add_distrib (s := {X | IsLocDomain S j X ∧ z ∈ X}) (f := fun X => E X (currentPair S hG X U) z)
      (g := fun X => a * E' X (currentPair S hG X U) z) (hfin z)).trans (congrArg (regularSumAt hG j E U z + ·) (mul_finsum_mem _ a).symm)
  refine Eq.trans (finsum_congr fun z => finsum_congr fun _ => e z)
    ((finsum_mem_add_distrib (f := fun z => regularSumAt hG j E U z) (g := fun z => a * regularSumAt hG j E' U z) (S.finite_TL hj)).trans ?_)
  exact congrArg (_ + ·) (mul_finsum_mem _ a).symm

/-- **The families with real sums** at the minimal configurations, up to the value at the trivial data, are closed under real linear combinations. -/
theorem realSums_add_mul {S : SeqDom} {aV0 : ℝ} {j : ℕ} {hj : j ≤ S.k} {E E' : TermFamily (N := N) S} (h : RealSums hG S aV0 j hj E)
    (h' : RealSums hG S aV0 j hj E') (a : ℝ) : RealSums hG S aV0 j hj fun X q z => E X q z + (a : ℂ) * E' X q z := by
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨ε', hε', h'⟩ := h'
  refine ⟨min ε ε', lt_min hε hε', fun B hB hBn U U₁ hU hU₁ => ?_⟩
  have h1 := h B hB (fun c => (hBn c).trans (min_le_left _ _)) U U₁ hU hU₁
  have h2 := h' B hB (fun c => (hBn c).trans (min_le_right _ _)) U U₁ hU hU₁
  rw [sum_regularSumAt_add_mul hj, sum_regularSumAt_add_mul hj, add_sub_add_comm, ← mul_sub, Complex.add_im, h1, Complex.im_ofReal_mul, h2, mul_zero,
    add_zero]

omit [NeZero N] in
/-- A family whose sums at the minimal configurations for small real data are real has the property `RealSums`. -/
theorem realSums_of_im {S : SeqDom} {aV0 : ℝ} {j : ℕ} {hj : j ≤ S.k} {E : TermFamily (N := N) S} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ W, SmallMin hG S aV0 j hj ε W → (∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j E W z).im = 0) :
    RealSums hG S aV0 j hj E := by
  refine ⟨ε, hε, fun B hB hBn U U₁ hU hU₁ => ?_⟩
  have e : (fun _ => 1 : LBond (fullSeq S j hj) → (Matrix (Fin N) (Fin N) ℂ)ˣ) = fun c => expU (Complex.I • (0 : LBond (fullSeq S j hj) → Matrix (Fin N) (Fin N) ℂ) c) :=
    funext fun c => Units.ext (by rw [Pi.zero_apply, smul_zero, expU_val, NormedSpace.exp_zero, Units.val_one])
  rw [Complex.sub_im, h U ⟨B, hB, hBn, hU⟩, h U₁ ⟨0, fun _ => G.zero_mem_lie, fun _ => by rw [Pi.zero_apply, norm_zero]; exact hε.le, e ▸ hU₁⟩, sub_zero]

/-- The conditions on the numbers for smaller constants. -/
theorem CovNumbers.mono {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {B₃ : ℝ} {mM m R m' R' : ℕ} {a₆ c₀ a a₆' c₀' a' α₀ α₁ r ε₁ : ℝ}
    (h : CovNumbers P₀ ν B₃ mM m R a₆ c₀ a α₀ α₁ r ε₁) (hm : m' ≤ m) (hR : R' ≤ R) (h6 : a₆ ≤ a₆') (hc : c₀ ≤ c₀') (ha : a ≤ a') :
    CovNumbers P₀ ν B₃ mM m' R' a₆' c₀' a' α₀ α₁ r ε₁ where
  layer := h.layer
  mesh := h.mesh
  βd := h.βd
  hm := hm.trans h.hm
  hR := (hR.trans h.hR).trans (Nat.pow_le_pow_right R₀.Lpos (by omega))
  α₀_pos := h.α₀_pos
  α₁_pos := h.α₁_pos
  α₀_le := h.α₀_le.trans h6
  α₁_le := h.α₁_le.trans h6
  r_nonneg := h.r_nonneg
  r_le := h.r_le.trans (mul_le_mul_of_nonneg_right hc (lt_min h.α₀_pos h.α₁_pos).le)
  r_le_a := h.r_le_a.trans ha
  r_le_eps := h.r_le_eps.trans (mul_le_mul_of_nonneg_right hc (by have := P₀.one_le_C_d; have := P₀.C_d'_pos; have := P₀.aV1'_pos; positivity))
  ε₁_le := h.ε₁_le.trans ha

section Defs

variable {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
  {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 𝒞' : StepCouplings ρ 𝒢 α₀ α₁ E₀}

/-- **A class of pairs with gauge fields for the new terms** (see the module documentation). -/
structure IsArgClass (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (T : ∀ j : ℕ, OldFamily 𝒢.Q j α₀ α₁ E₀ κ) (Br : ℝ) (hBr : 1 ≤ Br)
    (a₀ a₁ : ℝ) (𝔒 : ∀ Z : Set 𝒢.Tr, Set (PairOn (N := N) 𝒢.S Z × SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) N)) : Prop where
  rep : ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → ∀ q U, (q, U) ∈ 𝔒 Z → ∃ A', PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁ a₀ q U A'
  args : ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → ∀ q U, (q, U) ∈ 𝔒 Z → ∀ j, 1 ≤ j → j ≤ n → ∀ Y ⊆ Z, IsLocDomain 𝒢.S j Y →
    (restrictPairTo 𝒢.S Z Y q, restrictRealTo 𝒢.S Z Y U) ∈ (T j).dom.arg Y
  gauge : ∀ Z q U, (q, U) ∈ 𝔒 Z → ∀ w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) →
    (gaugePair 𝒢.S w q, supportGauge U w) ∈ 𝔒 Z
  interior : ∀ Z q U, (q, U) ∈ 𝔒 Z → ∀ q' : PairOn (N := N) 𝒢.S Z, q'.1 = q.1 →
    (∀ b : XBonds 𝒢.S Z, IsInteriorBond 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) b.val.1 b.val.2 → q'.2 b = q.2 b) → (∀ b, q'.2 b ∈ G.lieC) → (q', U) ∈ 𝔒 Z

theorem IsArgClass.pairArgs {T : ∀ j : ℕ, OldFamily 𝒢.Q j α₀ α₁ E₀ κ} {Br : ℝ} {hBr : 1 ≤ Br} {a₀ a₁ : ℝ}
    {𝔒 : ∀ Z : Set 𝒢.Tr, Set (PairOn (N := N) 𝒢.S Z × SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) N)}
    (h : IsArgClass 𝒢 T Br hBr a₀ a₁ 𝔒) {Z : Set 𝒢.Tr} (hZ : IsLocDomain 𝒢.S (n + 1) Z) {q U} (hq : (q, U) ∈ 𝔒 Z) : PairArgs 𝒢.OD T Z q U :=
  fun j Y _ hm hY => h.args Z hZ q U hq j hm.1 hm.2.1 Y hY hm.2.2.2.1

/-- **The pairs of a gauge field `W` are representatives of the space over `W`**, on the domains of the scale `n + 1`. -/
def SelfRep (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (Br : ℝ) (hBr : 1 ≤ Br) (a₀ a₁ : ℝ) (W : Config N (SequenceAverages.N0 𝒢.S)) : Prop :=
  ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → ∃ A', PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁ a₀ (currentPair 𝒢.S hG Z W)
    (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) W) A'

variable (X : FluctStep 𝔫 𝒢 𝒞) (X' : FluctStep 𝔫 𝒢 𝒞') (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) (Br : ℝ) (hBr : 1 ≤ Br)

/-- **The family `𝐄_g^{(n+1)}`** (`eq:collected-step`): the difference of the new terms for two couplings. -/
def gain : TermFamily (N := N) 𝒢.S := fun Z q z => X'.newE 𝒱 Br hBr Z q z - X.newE 𝒱 Br hBr Z q z

/-- **`𝐄_g(X, ·, z) = N_X⁻¹(𝖤_c - 𝖤)(X; ·)`** for two steps with the same numbers of the determinant. -/
theorem gain_eq (hg : 𝒞'.g = 𝒞.g) (hb : BgArgs 𝒢.OD 𝒞'.T 𝒢.D.U) {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hW : W ⊆ X.ΛF)
    (q : PairOn (N := N) 𝒢.S (X.gs W)) (z : 𝒢.Tr) :
    gain X (X.withC 𝒞' hg hb) 𝒱 Br hBr (X.gs W) q z =
      (((𝒢.S.TL (n + 1) ∩ X.gs W).ncard : ℝ) : ℂ)⁻¹ * ((X.withC 𝒞' hg hb).Ep 𝒱 hW q - X.Ep 𝒱 hW q) := by
  have h1 := congrFun ((X.withC 𝒞' hg hb).Et_gs 𝒱 hW) q
  have h0 := congrFun (X.Et_gs 𝒱 hW) q
  show (((𝒢.S.TL (n + 1) ∩ X.gs W).ncard : ℝ) : ℂ)⁻¹ * ((X.withC 𝒞' hg hb).Et 𝒱 (X.gs W) q + X.Ed Br hBr (X.gs W) q + X.Zd Br hBr (X.gs W) q) -
    (((𝒢.S.TL (n + 1) ∩ X.gs W).ncard : ℝ) : ℂ)⁻¹ * (X.Et 𝒱 (X.gs W) q + X.Ed Br hBr (X.gs W) q + X.Zd Br hBr (X.gs W) q) = _
  rw [← h1, ← h0]
  ring

omit [NeZero N] in
/-- The restriction of a transform of a gauge field is the transform of the restriction. -/
theorem restrictRealTo_supportGauge {S : SeqDom} {Y Z : Set (Tor (ellT S.L S.mT))} (hY : Y ⊆ Z)
    (U : SupportedConfig S (RetainedSmallField.fineSet S Z) N) (w : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    restrictRealTo S Z Y (supportGauge U w) = supportGauge (restrictRealTo S Z Y U) w := funext fun b => by
  have hb := bond_mem_of_subset S hY b
  have h2 : supportedConfigValue S (RetainedSmallField.fineSet S Y) (restrictRealTo S Z Y U) b.val.1 b.val.2 =
      supportedConfigValue S (RetainedSmallField.fineSet S Z) U b.val.1 b.val.2 := configValue_on S _ b.2
  show supportedConfigValue S _ (supportGauge U w) b.val.1 b.val.2 =
    w b.val.2 * supportedConfigValue S (RetainedSmallField.fineSet S Y) (restrictRealTo S Z Y U) b.val.1 b.val.2 * (w (b.val.2 + CoreLean.unit _ b.val.1))⁻¹
  rw [h2]
  exact configValue_on S _ hb

/-- The transforms of the arguments at a minimal configuration. -/
theorem pairArgs_gauge {T : ∀ j : ℕ, OldFamily 𝒢.Q j α₀ α₁ E₀ κ}
    (hag : ∀ j Y q U, (q, U) ∈ (T j).dom.arg Y → ∀ w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) →
      (gaugePair 𝒢.S w q, supportGauge U w) ∈ (T j).dom.arg Y) {Z : Set 𝒢.Tr} {q : PairOn (N := N) 𝒢.S Z}
    {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) N} (h : PairArgs 𝒢.OD T Z q U)
    {w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : ∀ x, w x ∈ G.carrier) :
    PairArgs 𝒢.OD T Z (gaugePair 𝒢.S w q) (supportGauge U w) := fun j Y z hm hY => by
  have h1 := hag j Y _ _ (h j Y z hm hY) w hw
  rw [restrictPairTo_gaugePair hY, restrictRealTo_supportGauge hY]
  exact h1

end Defs

/-- **`thm:collected-step`(i) for `𝐄_g`** (see the module documentation). The numbers are chosen as in `sum_exp_path`. The first family has the constant `E₀`
and the second the constant `aE₀`, `0 < a ≤ 1`, on one class of pairs, whose arguments contain the transforms of the arguments and the minimal
configurations for small real data; the potentials are formed for the constant `E₁ ≥ 2E₀`. -/
theorem gain_termsOn (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ cΓ γ₀ : ℝ, 0 < cΓ ∧ 0 < γ₀ ∧ ∀ {aV0 aV1 B₃ εBF : ℝ} (_ : 1 ≤ B₃) (_ : StepDataExist hG R₀.L aV0 aV1 B₃ εBF) {rM : ℝ}
      (_ : 0 < rM) (_ : ∃ r, G.IsLogRadius r ∧ rM ≤ r / (16 * Lr (hS R₀))),
    ∃ (m R : ℕ) (a₆ c₀ ac : ℝ), 0 < a₆ ∧ 0 < c₀ ∧ 0 < ac ∧ ∀ r : ℝ, 0 < r → ∃ εc : ℝ, 0 < εc ∧
    ∀ {ν : SettingNumbers} {κ mm cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ E₁ a : ℝ} {𝔫 : FluctNums}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM},
      𝔫.rM = rM → 𝔫.F.cGam ≤ cΓ → 𝔫.γ ≤ γ₀ → 𝔫.εf ≤ εc → 0 < cloc → 𝒢.IsTorus →
      CovNumbers P₀ ν B₃ mM m R a₆ c₀ ac α₀ α₁ r 𝒢.D.ε₁ →
      ∀ (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (𝒞c : StepCouplings ρ 𝒢 α₀ α₁ (a * E₀)) (hE₀ : 0 < E₀) (ha : 0 < a) (_ : a ≤ 1) (_ : 2 * E₀ ≤ E₁)
        (hd : ∀ j, (𝒞c.T j).dom = (𝒞.T j).dom) (href : LineRef 𝒞 𝒞c hd)
        (h0 : E₀ + |(0 : ℝ)| * (a * E₀) ≤ E₁) (h1 : E₀ + |(1 : ℝ)| * (a * E₀) ≤ E₁)
        (X : FluctStep 𝔫 𝒢 (𝒞.line 𝒞c hE₀ (mul_pos ha hE₀).le hd href 0 h0))
        (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₁),
      𝒢.D.U = (fun _ _ => 1) →
      -- the steps with other data
      (∀ 𝒞' : StepCouplings ρ 𝒢 α₀ α₁ E₁, 𝒞'.g = 𝒞.g → ∀ (D : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W) (h : B₃ * D.ε₁ ≤ cloc),
        BgArgs 𝒢.OD 𝒞'.T D.U → ∃ X' : FluctStep 𝔫 (𝒢.withD D h) (𝒞'.withD D h), X'.cut = X.cut) →
      ∀ {χ₀ : ℝ → ℝ}, (∀ b, X.cut.χ b = χ₀) → (∀ᵐ t ∂(volume : Measure ℝ), 0 < t → ContinuousAt χ₀ t) → X.SpaceRadii 𝒢.Q.Br α₀ α₁ →
      ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ → mm / 2 ≤ a₀ → a₀ ≤ a₆ → a₁ ≤ a₆ →
      -- the arguments of the classes
      (∀ j Y q U, (q, U) ∈ (𝒞.T j).dom.arg Y → ∀ w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) →
        (gaugePair 𝒢.S w q, supportGauge U w) ∈ (𝒞.T j).dom.arg Y) →
      ∀ {ε₁ : ℝ}, 0 < ε₁ → (∀ W, SmallMin hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) 𝒢.step.lt_k ε₁ W → BgArgs 𝒢.OD 𝒞.T W) →
      -- the first family
      (∀ W, SmallMin hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) 𝒢.step.lt_k ε₁ W → SelfRep 𝒢 Br hBr a₀ a₁ W → ∀ rr : TorusIsometry 𝒢.S (n + 1),
        SmallMin hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) 𝒢.step.lt_k ε₁ (isometryConfig 𝒢.S rr W) → SelfRep 𝒢 Br hBr a₀ a₁ (isometryConfig 𝒢.S rr W) →
        ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) (isometryConfig 𝒢.S rr W) z =
          ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) W z) →
      -- (iii)
      ((∀ j, 1 ≤ j → ∀ hjn : j ≤ n, RealSums hG 𝒢.S 𝒢.Q.P.aV0 j (hjn.trans 𝒢.step.lt_k.le) (𝒞.T j).E ∧
          RealSums hG 𝒢.S 𝒢.Q.P.aV0 j (hjn.trans 𝒢.step.lt_k.le) (𝒞c.T j).E) →
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ∀ W, SmallMin hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) 𝒢.step.lt_k ε W → SelfRep 𝒢 Br hBr a₀ a₁ W ∧
          (∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1)
            (gain X (X.withC (𝒞.line 𝒞c hE₀ (mul_pos ha hE₀).le hd href 1 h1) rfl X.bgArgs) 𝒱 Br hBr) W z).im = 0) ∧
      -- (i)
      ∀ {κr : ℝ}, 11 / 10 * κ ≤ κr → κr ≤ 5 / 4 * κ → 5 * (X.C₁₁ * 𝔫.εf) ≤ PolymerGrid.c7 * Real.exp (-3 * κr) →
      ∀ {𝔒 : ∀ Z : Set 𝒢.Tr, Set (PairOn (N := N) 𝒢.S Z × SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) N)},
      IsArgClass 𝒢 𝒞.T Br hBr a₀ a₁ 𝔒 →
      ∃ T : WilsonLoop.TermsOn 𝒢.Q (n + 1) 𝔒 (a * Real.exp (-3 * κ)) (κr - PolymerGrid.kappa2),
        T.E = gain X (X.withC (𝒞.line 𝒞c hE₀ (mul_pos ha hE₀).le hd href 1 h1) rfl X.bgArgs) 𝒱 Br hBr := by
  haveI := RetainedUnit.compactSpace_carrier G hGc
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨rl, hrl⟩ := GaugeGroup.exists_isLogRadius G
  have hrl0 : 0 < Real.log (1 + rl) / 3 := div_pos (Real.log_pos (by linarith only [hrl.pos])) (by norm_num)
  obtain ⟨c₁, g₁, hc₁, hg₁, H₁⟩ := sum_exp_path G hG hGc hconn hN R₀ hR₀ P₀ hP₀ hh hPG
  obtain ⟨g₂, hg₂, H₂⟩ := Ep_along hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₃, hc₃, g₃, hg₃, H₃⟩ := new_grid_covariant hG hGc hconn hN R₀ hR₀ P₀ hP₀ hh hPG
  obtain ⟨c₄, hc₄, g₄, hg₄, H₄⟩ := new_perm_covariant hG hGc hconn hN R₀ hR₀ P₀ hP₀ hh hPG
  obtain ⟨cg, hcg, H₅⟩ := pairSpaceRep_gauge G hG hGc hconn R₀ P₀ hP₀
  refine ⟨min c₁ (min c₃ c₄), min g₁ (min g₂ (min g₃ (min g₄ (Real.log (1 + rl) / 3)))), by positivity, by positivity, ?_⟩
  intro aV0 aV1 B₃ εBF hB₃ hData rM hrM hrMG
  obtain ⟨m, R, a₆, c₀, ac, ha₆, hc₀, hac, H₁⟩ := H₁ hB₃ hData hrM hrMG
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  have hL1 : (1 : ℝ) ≤ R₀.L := by exact_mod_cast R₀.Lpos
  refine ⟨m, R, min a₆ (cg / (R₀.L : ℝ) ^ 2), c₀, ac, lt_min ha₆ (by positivity), hc₀, hac, fun r hr => ?_⟩
  obtain ⟨εc, hεc, H₁⟩ := H₁ r hr
  refine ⟨εc, hεc, ?_⟩
  intro ν κ mm cloc k n mM ρ α₀ α₁ E₀ E₁ a 𝔫 𝒢 hrM' hcG hγ hεf hcl hT hNum 𝒞 𝒞c hE₀ ha ha1 hE₁ hd href h0 h1 X 𝒱 hDU hEx χ₀ hχ hχc hRo Br hBr hBrQ a₀ a₁ hR hmm
    ha₀ ha₁ hag ε₁ hε₁ hbg hcov₀
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  obtain ⟨hc₁', hc'⟩ := le_min_iff.1 hcG
  obtain ⟨hc₃', hc₄'⟩ := le_min_iff.1 hc'
  obtain ⟨hγ₁, hγ'⟩ := le_min_iff.1 hγ
  obtain ⟨hγ₂, hγ'⟩ := le_min_iff.1 hγ'
  obtain ⟨hγ₃, hγ'⟩ := le_min_iff.1 hγ'
  obtain ⟨hγ₄, hγr⟩ := le_min_iff.1 hγ'
  have hΛ : ∀ Z : Set 𝒢.Tr, Z ⊆ 𝒢.Λ := fun Z => by rw [hT.Λ]; exact subset_univ _
  have hEc : 0 ≤ a * E₀ := (mul_pos ha hE₀).le
  -- the couplings with the parameter
  have hs : ∀ s : Icc (0 : ℝ) 1, E₀ + |(s : ℝ)| * (a * E₀) ≤ E₁ := fun s => by
    have h2 : |(s : ℝ)| * (a * E₀) ≤ 1 * (1 * E₀) := by
      rw [abs_of_nonneg s.2.1]
      exact mul_le_mul s.2.2 (mul_le_mul_of_nonneg_right ha1 hE₀.le) hEc zero_le_one
    linarith only [h2, hE₁]
  have ha2 : E₀ + |a⁻¹| * (a * E₀) ≤ E₁ := by
    rw [abs_of_pos (inv_pos.2 ha), inv_mul_cancel_left₀ ha.ne']
    linarith only [hE₁]
  let 𝒞s : Icc (0 : ℝ) 1 → StepCouplings ρ 𝒢 α₀ α₁ E₁ := fun s => 𝒞.line 𝒞c hE₀ hEc hd href s (hs s)
  let Xs : ∀ s, FluctStep 𝔫 𝒢 (𝒞s s) := fun s => X.withC (𝒞s s) rfl X.bgArgs
  have hRs : ∀ s, (Xs s).SpaceRadii Br a₀ a₁ := fun s => ⟨hR.pos₀, hR.pos₁, hR.sum, hR.seven, hR.three, hR.five⟩
  let X₁ : FluctStep 𝔫 𝒢 (𝒞.line 𝒞c hE₀ hEc hd href 1 h1) := X.withC (𝒞.line 𝒞c hE₀ hEc hd href 1 h1) rfl X.bgArgs
  have hR₁ : X₁.SpaceRadii Br a₀ a₁ := ⟨hR.pos₀, hR.pos₁, hR.sum, hR.seven, hR.three, hR.five⟩
  have hRo₁ : X₁.SpaceRadii 𝒢.Q.Br α₀ α₁ := ⟨hRo.pos₀, hRo.pos₁, hRo.sum, hRo.seven, hRo.three, hRo.five⟩
  have hge : ∀ {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hW : W ⊆ X.ΛF) (q : PairOn (N := N) 𝒢.S (X.gs W)) (z : 𝒢.Tr),
      gain X X₁ 𝒱 Br hBr (X.gs W) q z = (((𝒢.S.TL (n + 1) ∩ X.gs W).ncard : ℝ) : ℂ)⁻¹ * (X₁.Ep 𝒱 hW q - X.Ep 𝒱 hW q) := fun hW q z =>
    gain_eq (𝒞' := 𝒞.line 𝒞c hE₀ hEc hd href 1 h1) X 𝒱 Br hBr rfl X.bgArgs hW q z
  have hdomain : ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → ∃ W : Finset (scaleGrid 𝒢.S (n + 1)).Idx, W ⊆ X.ΛF ∧ Z = X.gs W := fun Z hZ => by
    have e : gset 𝒢.S (n + 1) (scaleCubesIn 𝒢.S hj Z) = Z := gset_cubesIn hj hZ.isCubeUnion
    refine ⟨_, (gset_subset_iff hj).1 ?_, e.symm⟩
    rw [e, X.gset_ΛF]
    exact hΛ Z
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hϱ', hβb⟩ := id 𝒢.numbers.P_eq
  -- the transform of a representative
  have hrg : ∀ {Z : Set 𝒢.Tr} {q : PairOn (N := N) 𝒢.S Z} {U A'}, PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁ a₀ q U A' →
      ∀ w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) →
        ∃ A₂, PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁ a₀ (gaugePair 𝒢.S w q) (supportGauge U w) A₂ := fun h w hw => by
    have hL2 : (0 : ℝ) < (R₀.L : ℝ) ^ 2 := by positivity
    refine ⟨_, H₅ 𝒢.S (𝒢.Q.withBr Br hBr) 𝒢.L_eq 𝒢.numbers.P_eq (by show 𝒢.Q.P.ϱ ≤ 𝒢.Q.layer.ϱb; rw [hϱ', 𝒢.numbers.layer_eq]; exact hNum.layer)
      (by show 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM; rw [𝒢.L_eq, 𝒢.numbers.mc_eq, 𝒢.mM_eq]; exact hNum.mesh) hj hR.pos₀.le hR.pos₁ ?_ ?_ h w hw⟩
    · rw [𝒢.L_eq]; exact (le_div_iff₀' hL2).1 (ha₀.trans (min_le_right _ _))
    · rw [𝒢.L_eq]
      have h2 := (le_div_iff₀' hL2).1 (ha₁.trans (min_le_right _ _))
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hR.pos₁.le) h2
      rw [sq]; exact le_mul_of_one_le_left hL0.le hL1
  -- the increment at a real pair and at its transform
  have hgg : ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → ∀ q U A', PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁ a₀ q U A' → PairArgs 𝒢.OD 𝒞.T Z q U →
      𝒢.PairReal q → ∀ w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) →
        ∀ z, gain X X₁ 𝒱 Br hBr Z (gaugePair 𝒢.S w q) z = gain X X₁ 𝒱 Br hBr Z q z := by
    intro Z hZ q U A' h hA hq w hw z
    obtain ⟨W, hW, rfl⟩ := hdomain Z hZ
    obtain ⟨A₂, h2⟩ := hrg h w hw
    have hA2 := pairArgs_gauge hag hA hw
    rw [hge hW, hge hW, X.Ep_gauge_real 𝒱 hW hBr hBrQ hR hrl hγr hw h hA h2 hA2 hq,
      X₁.Ep_gauge_real 𝒱 hW hBr hBrQ hR₁ hrl hγr hw h hA h2 hA2 hq]
  -- the trivial background
  have htriv : ∀ (g : LatSym 𝒢.S) j (Y : Set 𝒢.Tr), (g.pair (currentPair 𝒢.S hG Y 𝒢.D.U),
      g.real (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S Y) 𝒢.D.U)) ∈ (𝒞.T j).dom.arg (g.E '' Y) := fun g j Y => by
    rw [hDU]
    have h2 := (𝒞.T j).dom.trivial_arg (g.E '' Y)
    rw [← g.pair_trivial hG, ← g.real_trivial] at h2
    exact h2
  obtain ⟨ε, hε, H₁⟩ := H₁ (ρ := ρ) (E₀ := E₁) hrM' hc₁' hγ₁ hεf hcl hT { hNum with
    α₀_le := hNum.α₀_le.trans (min_le_left _ _)
    α₁_le := hNum.α₁_le.trans (min_le_left _ _) } hBr hBrQ hR.pos₀ hR.pos₁ hmm (ha₀.trans (min_le_left _ _)) (ha₁.trans (min_le_left _ _)) hj hε₁
  -- the sums at a minimal configuration are continuous in the parameter
  have hcts : ∀ V, SmallMin hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) hj ε₁ V → SelfRep 𝒢 Br hBr a₀ a₁ V →
      Continuous fun s => ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) ((Xs s).newE 𝒱 Br hBr) V z := fun V hV hrep => by
    have hVG : ∀ μ x, V μ x ∈ G.carrier := hV.elim fun B' h => h.2.2.1.1
    have hfin : ∀ z, {Z : Set 𝒢.Tr | IsLocDomain 𝒢.S (n + 1) Z ∧ z ∈ Z}.Finite := fun z => (locDomains_finite 𝒢.S hj).subset fun Z hZ => hZ.1
    have e : (fun s => ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) ((Xs s).newE 𝒱 Br hBr) V z) = fun s =>
        ∑ z ∈ (𝒢.S.finite_TL hj).toFinset, ∑ Z ∈ (hfin z).toFinset, (Xs s).newE 𝒱 Br hBr Z (currentPair 𝒢.S hG Z V) z := funext fun s => by
      rw [finsum_mem_eq_finite_toFinset_sum _ (𝒢.S.finite_TL hj)]
      exact Finset.sum_congr rfl fun z _ => finsum_mem_eq_finite_toFinset_sum _ (hfin z)
    rw [e]
    refine continuous_finsetSum _ fun z _ => continuous_finsetSum _ fun Z hZ => ?_
    have hZd := ((hfin z).mem_toFinset.1 hZ).1
    exact FluctStep.newE_continuous Xs 𝒱 (line_cont 𝒞 𝒞c hE₀ hEc hd href hs) (fun _ => rfl) (fun b => by rw [hχ b]; exact hχc) hBr hBrQ hRs hrl hγr hZd (hΛ Z)
      (hrep Z hZd).choose_spec (fun _ => (hbg V hV).pair subset_rfl) (currentPair_real hG Z hVG).1 (currentPair_real hG Z hVG).2 z
  -- the gauge transformation
  have hgs : ∀ V, SmallMin hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) hj ε₁ V → SelfRep 𝒢 Br hBr a₀ a₁ V →
      ∀ w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) →
      ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (gain X X₁ 𝒱 Br hBr) (V.gauge w) z =
        ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (gain X X₁ 𝒱 Br hBr) V z := fun V hV hrep w hw => by
    have hVG : ∀ μ x, V μ x ∈ G.carrier := hV.elim fun B' h => h.2.2.1.1
    refine finsum_congr fun z => finsum_congr fun _ => finsum_congr fun Z => finsum_congr fun hZ => ?_
    rw [← currentPair_gauge 𝒢.S hG Z V w fun x => hComplex (hw x)]
    exact hgg Z hZ.1 _ _ _ (hrep Z hZ.1).choose_spec ((hbg V hV).pair subset_rfl) (currentPair_real hG Z hVG) w hw z
  refine ⟨fun hreal => ⟨min ε ε₁, lt_min hε hε₁, min_le_right _ _, fun W hW => ?_⟩, ?_⟩
  · -- (iii): the exponential of the sum is real for every value of the parameter
    obtain ⟨B, hB, hBn, hW⟩ := hW.mono (min_le_left ε ε₁)
    obtain ⟨Wp, -, hWp, hOrb, -, hIso⟩ := H₁ B hB hBn
    obtain ⟨-, -, hIso⟩ := hIso SignedPerm.idPerm 0 (𝒢.S.ef_mem_TL_of fun ν => ⟨0, by rw [mul_zero, Int.cast_zero]; rfl⟩)
    have hXs := fun s => hIso (Xs s) 𝒱 (hEx (𝒞s s) rfl) hχ (hRs s) hbg 1
    obtain ⟨w, hw, rfl⟩ := hOrb W hW
    have hrep1 : SelfRep 𝒢 Br hBr a₀ a₁ (Wp 1) := fun Z hZ => ⟨_, ((hXs 0).1 Z hZ).1⟩
    have hre : ∀ s, (Complex.exp (∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) ((Xs s).newE 𝒱 Br hBr) (Wp 1) z)).im = 0 := fun s =>
      (hXs s).2.2 fun j hj1 hjn => realSums_add_mul (hreal j hj1 hjn).1 (hreal j hj1 hjn).2 s
    have key := im_eq_of_exp_real ((hcts _ (hWp 1) hrep1).comp continuous_projIcc) fun s => hre (projIcc 0 1 zero_le_one s)
    have key1 : (∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X₁.newE 𝒱 Br hBr) (Wp 1) z).im =
        (∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 Br hBr) (Wp 1) z).im := by
      have h2 : (∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) ((Xs (projIcc 0 1 zero_le_one 1)).newE 𝒱 Br hBr) (Wp 1) z).im =
        (∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) ((Xs (projIcc 0 1 zero_le_one 0)).newE 𝒱 Br hBr) (Wp 1) z).im := key
      rw [projIcc_right, projIcc_left] at h2
      exact h2
    refine ⟨fun Z hZ => ?_, ?_⟩
    · obtain ⟨A', h⟩ := hrep1 Z hZ
      obtain ⟨A₂, h2⟩ := hrg h w hw
      rw [currentPair_gauge 𝒢.S hG Z (Wp 1) w fun x => hComplex (hw x), supportGauge_restrict] at h2
      exact ⟨A₂, h2⟩
    · rw [hgs _ (hWp 1) hrep1 w hw]
      exact (congrArg Complex.im (sum_regularSumAt_sub hj _ _ _)).trans (by rw [Complex.sub_im, key1, sub_self])
  intro κr hκ₁ hκ₂ h5 𝔒 h𝔒
  refine ⟨{ E := gain X X₁ 𝒱 Br hBr
            holo := fun Z hZ z hz U φ _ hφ hD => ?_
            gauge_inv := fun Z hZ z hz q hq hq1 hq2 w hw _ => ?_
            bound := fun Z hZ z hz q hq => ?_
            sum_covariant := fun _ => ?_
            grid_covariant := fun t ht Z hZ hsm z hz q U hq hq' => ?_
            perm_covariant := fun P hP Z hZ z hz q U hq hq1 hq2 hq' => ?_
            interior_local := fun Z hZ z hz q hq q' hq' he hi => ?_ }, rfl⟩
  · -- (i)
    obtain ⟨W, hW, rfl⟩ := hdomain Z hZ
    have hm : ∀ v ∈ φ.domain, (∃ A', PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) (X.gs W) a₀ a₁ a₀ (φ.toFun v) U A') ∧
        PairArgs 𝒢.OD 𝒞.T (X.gs W) (φ.toFun v) U := fun v hv => ⟨h𝔒.rep _ hZ _ _ (hD hv).1, h𝔒.pairArgs hZ (hD hv).1⟩
    have h2 := (H₂ X 𝒱 hγ₂ hNum.layer hNum.mesh hW hBr hBrQ hR).1 φ.isOpen_domain hφ U hm
    have h3 := (H₂ X₁ 𝒱 hγ₂ hNum.layer hNum.mesh hW hBr hBrQ hR₁).1 φ.isOpen_domain hφ U hm
    exact ((h3.sub h2).const_mul _).congr fun v _ => hge hW _ z
  · -- (ii)
    obtain ⟨U, hU⟩ := hq
    obtain ⟨A', h⟩ := h𝔒.rep Z hZ q U hU
    exact hgg Z hZ q U A' h (h𝔒.pairArgs hZ hU) ⟨hq1, hq2⟩ w hw z
  · -- (iii)
    obtain ⟨W, hW, rfl⟩ := hdomain Z hZ
    obtain ⟨U, hU⟩ := hq
    obtain ⟨A', h⟩ := h𝔒.rep _ hZ q U hU
    rw [hge hW]
    have hN1 : (1 : ℝ) ≤ ((𝒢.S.TL (n + 1) ∩ X.gs W).ncard : ℝ) := by
      exact_mod_cast (ncard_pos ((𝒢.S.finite_TL hj).inter_of_left _)).2 ⟨z, hz⟩
    have hb := X.Ep_schwarz 𝒱 ha.le (ha1.trans_lt one_lt_two) (line_isLine 𝒞 𝒞c hE₀ hEc hd href ha.ne' h0 h1 ha2) hκ₁ hκ₂ h5 hW hBr hBrQ hR hrl hγr h
      (h𝔒.pairArgs hZ hU)
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hb.trans (le_of_eq ?_)))
    · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hN1)]
      exact inv_le_one_of_one_le₀ hN1
    · rw [linearSize_gset hj W, mul_assoc, neg_mul, neg_mul]
  · -- (iv)
    refine ⟨ε, hε, fun rr B hB hBn U hU _ _ => ?_⟩
    obtain ⟨P, t, ht⟩ := rr
    obtain ⟨Wp, -, hWp, hOrb, -, hIso⟩ := H₁ B hB hBn
    obtain ⟨-, hrW, hIso⟩ := hIso P t ht
    have hXs := fun s => hIso (Xs s) 𝒱 (hEx (𝒞s s) rfl) hχ (hRs s) hbg 1
    obtain ⟨w, hw, rfl⟩ := hOrb U hU
    have hrep1 : SelfRep 𝒢 Br hBr a₀ a₁ (Wp 1) := fun Z hZ => ⟨_, ((hXs 0).1 Z hZ).1⟩
    have hrep2 : SelfRep 𝒢 Br hBr a₀ a₁ (P.config t (Wp 1)) := fun Z hZ => ⟨_, ((hXs 0).1 Z hZ).2⟩
    have key := eq_of_exp_path ((hcts _ (hWp 1) hrep1).comp continuous_projIcc) ((hcts _ (hrW 1) hrep2).comp continuous_projIcc)
      (fun s => (hXs (projIcc 0 1 zero_le_one s)).2.1) (by
        show ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) ((Xs (projIcc 0 1 zero_le_one 0)).newE 𝒱 Br hBr) _ z =
          ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) ((Xs (projIcc 0 1 zero_le_one 0)).newE 𝒱 Br hBr) _ z
        rw [projIcc_left]
        exact hcov₀ _ (hWp 1) hrep1 ⟨P, t, ht⟩ (hrW 1) hrep2)
    have key1 : ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X₁.newE 𝒱 Br hBr) (P.config t (Wp 1)) z =
        ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X₁.newE 𝒱 Br hBr) (Wp 1) z := by
      have h2 : ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) ((Xs (projIcc 0 1 zero_le_one 1)).newE 𝒱 Br hBr) (P.config t (Wp 1)) z =
        ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) ((Xs (projIcc 0 1 zero_le_one 1)).newE 𝒱 Br hBr) (Wp 1) z := key
      rw [projIcc_right] at h2
      exact h2
    have e3 : isometryConfig 𝒢.S ⟨P, t, ht⟩ ((Wp 1).gauge w) = (P.config t (Wp 1)).gauge fun y => w (P.inv (y - t)) := P.config_gauge t _ w
    rw [e3, hgs _ (hrW 1) hrep2 _ fun y => hw _, hgs _ (hWp 1) hrep1 w hw]
    have h0' := hcov₀ _ (hWp 1) hrep1 ⟨P, t, ht⟩ (hrW 1) hrep2
    exact (sum_regularSumAt_sub hj _ _ _).trans ((congrArg₂ (· - ·) key1 h0').trans (sum_regularSumAt_sub hj _ _ _).symm)
  · -- (v)
    obtain ⟨A', h⟩ := h𝔒.rep Z hZ q U hq
    have hZ' := isLocDomain_trans (j := n + 1) ht hZ
    have e1 := (H₃ X 𝒱 hc₃' hγ₃ hNum.layer hNum.mesh hT.Λ (fun b b' => (hχ b).trans (hχ b').symm) hRo hBr hBrQ hR t ht Z hZ ⟨z, hz.2⟩ hsm
      (fun j Y _ => htriv (transSym 𝒢.S t) j Y) q U A' h (h𝔒.pairArgs hZ hq) (h𝔒.args _ hZ' _ _ hq')).2 z (z + 𝒢.S.ef t)
    have e2 := (H₃ X₁ 𝒱 hc₃' hγ₃ hNum.layer hNum.mesh hT.Λ (fun b b' => (hχ b).trans (hχ b').symm) hRo₁ hBr hBrQ hR₁ t ht Z hZ ⟨z, hz.2⟩ hsm
      (fun j Y _ => htriv (transSym 𝒢.S t) j Y) q U A' h (h𝔒.pairArgs hZ hq) (h𝔒.args _ hZ' _ _ hq')).2 z (z + 𝒢.S.ef t)
    exact congrArg₂ (· - ·) e2 e1
  · -- (vi)
    obtain ⟨A', h⟩ := h𝔒.rep Z hZ q U hq
    have hZ' := isLocDomain_perm P hP hZ
    have hb : ∀ j (Y : Set 𝒢.Tr), IsLocDomain 𝒢.S j Y → (permutePair 𝒢.S P (currentPair 𝒢.S hG Y 𝒢.D.U),
        permuteReal 𝒢.S P (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S Y) 𝒢.D.U)) ∈ (𝒞.T j).dom.arg (P.applyT '' Y) := fun j Y _ => by
      have h2 := permSym_pair P hP (currentPair 𝒢.S hG Y 𝒢.D.U) (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S Y) 𝒢.D.U)
      rw [← h2.1, ← h2.2]
      exact htriv (permSym 𝒢.S P hP) j Y
    have e1 := (H₄ X 𝒱 hc₄' hγ₄ hNum.layer hNum.mesh hT.Λ (fun b b' => (hχ b).trans (hχ b').symm) hRo hBr hBrQ hR P hP Z hZ ⟨z, hz.2⟩ hb q U A' h
      (h𝔒.pairArgs hZ hq) (h𝔒.args _ hZ' _ _ hq') ⟨hq1, hq2⟩).2 z (P.applyT z)
    have e2 := (H₄ X₁ 𝒱 hc₄' hγ₄ hNum.layer hNum.mesh hT.Λ (fun b b' => (hχ b).trans (hχ b').symm) hRo₁ hBr hBrQ hR₁ P hP Z hZ ⟨z, hz.2⟩ hb q U A' h
      (h𝔒.pairArgs hZ hq) (h𝔒.args _ hZ' _ _ hq') ⟨hq1, hq2⟩).2 z (P.applyT z)
    exact congrArg₂ (· - ·) e2 e1
  · -- (vii)
    obtain ⟨W, hW, rfl⟩ := hdomain Z hZ
    obtain ⟨U, hU⟩ := hq
    obtain ⟨U', hU'⟩ := hq'
    obtain ⟨A', h⟩ := h𝔒.rep _ hZ q U hU
    obtain ⟨A₂, h'⟩ := h𝔒.rep _ hZ q' U' hU'
    have hA : ∀ q₂ : PairOn (N := N) 𝒢.S (X.gs W), q₂.1 = q.1 → (∀ b : XBonds 𝒢.S (X.gs W),
        IsInteriorBond 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs W)) b.val.1 b.val.2 → q₂.2 b = q.2 b) → (∀ b, q₂.2 b ∈ G.lieC) →
        PairArgs 𝒢.OD 𝒞.T (X.gs W) q₂ U := fun q₂ e1 e2 e3 => h𝔒.pairArgs hZ (h𝔒.interior _ q U hU q₂ e1 e2 e3)
    have e1 := (H₂ X 𝒱 hγ₂ hNum.layer hNum.mesh hW hBr hBrQ hR).2 q U A' h hA q' he.symm (fun b hb => (hi b hb).symm) h'.second_mem
    have e2 := (H₂ X₁ 𝒱 hγ₂ hNum.layer hNum.mesh hW hBr hBrQ hR₁).2 q U A' h hA q' he.symm (fun b hb => (hi b hb).symm) h'.second_mem
    rw [hge hW, hge hW, e1, e2]

/-- **The conclusions of `thm:collected-step`(i), (iii) for `𝐄_g`**, for a step `X` on the torus with the background `1`, whose old terms are a first family
on the whole spaces with the constant `E₁ ⩽ ½E₀`. The first family is restricted to a class of pairs (`𝒞₁`), and the second one is a family on this class with
the constant `aE₁`, `a ⩽ 1` (`𝒞c`). The arguments of the class contain their transforms and the minimal configurations for small real data. Then the
step with the old terms `𝐄 + 𝐄_c` exists, and `𝐄_g`, the difference of the new terms, is a family of regular terms on every class `𝔒` of pairs whose
restrictions are arguments. -/
def GainTheorem {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
    {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
    (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) : Prop :=
  ∀ {E₁ a : ℝ} (𝒞₁ : StepCouplings ρ 𝒢 α₀ α₁ E₁) (𝒞c : StepCouplings ρ 𝒢 α₀ α₁ (a * E₁)) (hE₁ : 0 < E₁) (ha : 0 < a), a ≤ 1 → 2 * E₁ ≤ E₀ →
    ∀ (hd : ∀ j, (𝒞c.T j).dom = (𝒞₁.T j).dom) (href : LineRef 𝒞₁ 𝒞c hd) (h1 : E₁ + |(1 : ℝ)| * (a * E₁) ≤ E₀),
    -- the restriction of the first family
    𝒞₁.g = 𝒞.g → (∀ j, 1 ≤ j → j ≤ n → 𝒞₁.β j = 𝒞.β j) →
    (∀ j, 1 ≤ j → j ≤ n → ∀ Y, ∀ p ∈ (𝒞₁.T j).dom.set Y, ∀ z, (𝒞₁.T j).E Y p z = (𝒞.T j).E Y p z) →
    -- the class
    (∀ j Y q U, (q, U) ∈ (𝒞₁.T j).dom.arg Y → ∀ w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) →
      (gaugePair 𝒢.S w q, supportGauge U w) ∈ (𝒞₁.T j).dom.arg Y) →
    ∀ {ε₁ : ℝ}, 0 < ε₁ → (∀ W, SmallMin hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) 𝒢.step.lt_k ε₁ W → BgArgs 𝒢.OD 𝒞₁.T W) →
    ∃ X₁ : FluctStep 𝔫 𝒢 (𝒞₁.line 𝒞c hE₁ (mul_pos ha hE₁).le hd href 1 h1), X₁.cut = X.cut ∧
      -- (iii)
      ((∀ j, 1 ≤ j → ∀ hjn : j ≤ n, RealSums hG 𝒢.S 𝒢.Q.P.aV0 j (hjn.trans 𝒢.step.lt_k.le) (𝒞₁.T j).E ∧
          RealSums hG 𝒢.S 𝒢.Q.P.aV0 j (hjn.trans 𝒢.step.lt_k.le) (𝒞c.T j).E) →
        RealSums hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) 𝒢.step.lt_k (gain X X₁ 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br)) ∧
      -- (i)
      ∀ {κr : ℝ}, 11 / 10 * κ ≤ κr → κr ≤ 5 / 4 * κ → 5 * (X.C₁₁ * 𝔫.εf) ≤ PolymerGrid.c7 * Real.exp (-3 * κr) →
      ∀ {𝔒 : ∀ Z : Set 𝒢.Tr, Set (PairOn (N := N) 𝒢.S Z × SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) N)},
      IsArgClass 𝒢 𝒞₁.T 𝒢.Q.Br 𝒢.Q.one_le_Br α₀ α₁ 𝔒 →
      ∃ T : WilsonLoop.TermsOn 𝒢.Q (n + 1) 𝔒 (a * Real.exp (-3 * κ)) (κr - PolymerGrid.kappa2),
        ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → Z.Nonempty → ∀ q U, (q, U) ∈ 𝔒 Z → ∀ z, T.E Z q z = gain X X₁ 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br Z q z

/-- **The minimal configurations for small real data are transforms of configurations whose pairs are representatives over themselves**, on the domains of
every scale `j ⩽ n + 1` (`prop:localised-action`, the last paragraph, for the data of the minimal configuration). -/
def SelfReps {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
    (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (α₀ α₁ : ℝ) : Prop :=
  ∀ ε₁ : ℝ, 0 < ε₁ → ∃ ε : ℝ, 0 < ε ∧ ∀ W, SmallMin hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) 𝒢.step.lt_k ε W →
    ∃ (W₁ : Config N (SequenceAverages.N0 𝒢.S)) (w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, w x ∈ G.carrier) ∧
      W = W₁.gauge w ∧ SmallMin hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) 𝒢.step.lt_k ε₁ W₁ ∧
      ∀ j, 1 ≤ j → j ≤ n + 1 → ∀ Z, IsLocDomain 𝒢.S j Z →
        PairSpaceRep 𝒢.Q j Z α₀ α₁ α₀ (currentPair 𝒢.S hG Z W₁) (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) W₁) 0

/-- The property `SelfReps` of the settings on the torus. -/
theorem smallMin_selfReps (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    {aV0 aV1 B₃ εBF : ℝ} (hB₃1 : 1 ≤ B₃) (hData : StepDataExist hG R₀.L aV0 aV1 B₃ εBF) :
    ∃ (m R : ℕ) (a₆ : ℝ), 0 < a₆ ∧ ∀ {ν : SettingNumbers} {κ mm cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ c₀ a r : ℝ} {𝔫 : FluctNums}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} (_ : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      0 < cloc → 𝒢.IsTorus → CovNumbers P₀ ν B₃ mM m R a₆ c₀ a α₀ α₁ r 𝒢.D.ε₁ → mm / 2 ≤ α₀ → SelfReps 𝒢 α₀ α₁ := by
  obtain ⟨m, R, a₆, ha₆, HP⟩ := data_path G hG hGc hconn R₀ P₀ hP₀ hB₃1 hData
  refine ⟨m, R, a₆, ha₆, ?_⟩
  intro ν κ mm cloc k n mM ρ α₀ α₁ E₀ c₀ a r 𝔫 𝒢 𝒱 hcl hT hNum hmm ε₁ hε₁
  have hB₃ : 0 < B₃ := zero_lt_one.trans_le hB₃1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hϱ, hβb⟩ := id 𝒢.numbers.P_eq
  obtain ⟨e, he, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ B₃ * e ≤ cloc ∧ e ≤ ε₁ :=
    ⟨min (cloc / B₃) ε₁, by positivity, (le_div_iff₀' hB₃).1 (min_le_left _ _), min_le_right _ _⟩
  obtain ⟨ε, hε, HP⟩ := HP 𝒢.S 𝒢.Q 𝒢.L_eq 𝒢.numbers.P_eq (by rw [hϱ, 𝒢.numbers.layer_eq]; exact hNum.layer)
    (by rw [𝒢.L_eq, 𝒢.numbers.mc_eq, 𝒢.mM_eq]; exact hNum.mesh) (by rw [hβb, 𝒢.numbers.βd_eq]; exact hNum.βd) (by rw [𝒢.mM_eq]; exact hNum.hm)
    (by rw [𝒢.L_eq, 𝒢.mM_eq]; exact hNum.hR) 𝒢.step.sep 𝒢.wide 𝒢.step.lt_k hT.Ω 𝒢.step.empty hNum.α₀_pos hNum.α₁_pos hNum.α₀_le hNum.α₁_le e he
  refine ⟨ε, hε, fun W ⟨B, hB, hBn, hW⟩ => ?_⟩
  obtain ⟨D, -, hDε, -, hpU, hOrb, -, -⟩ := HP B hB hBn
  obtain ⟨w, hw, hWw⟩ := hOrb W hW
  refine ⟨(D 1).U, w, hw, hWw, (hpU 1).2.mono he2, fun j hj1 hj Z hZ => ?_⟩
  exact (𝒱.clauses (𝒢.withD ((D 1).ofUniv hT.W_eq) ((mul_le_mul_of_nonneg_left (hDε 1) hB₃.le).trans he1))).2.2.2.2.2.1 j hj1 hj Z hZ
    (by rw [show (𝒢.withD ((D 1).ofUniv hT.W_eq) ((mul_le_mul_of_nonneg_left (hDε 1) hB₃.le).trans he1)).S.Ω j = univ from hT.Ω j hj]; exact subset_univ _)
    𝒢.Q.Br 𝒢.Q.one_le_Br α₀ α₁ hmm hNum.α₁_pos

/-- **`thm:collected-step`(i), (iii) for `𝐄_g`** (see `GainTheorem`), with the numbers of `gain_termsOn`. -/
theorem gain_theorem (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ cΓ γ₀ : ℝ, 0 < cΓ ∧ 0 < γ₀ ∧ ∀ {aV0 aV1 B₃ εBF : ℝ} (_ : 1 ≤ B₃) (_ : StepDataExist hG R₀.L aV0 aV1 B₃ εBF) {rM : ℝ}
      (_ : 0 < rM) (_ : ∃ r, G.IsLogRadius r ∧ rM ≤ r / (16 * Lr (hS R₀))),
    ∃ (m R : ℕ) (a₆ c₀ ac : ℝ), 0 < a₆ ∧ 0 < c₀ ∧ 0 < ac ∧ ∀ r : ℝ, 0 < r → ∃ εc : ℝ, 0 < εc ∧
    ∀ {ν : SettingNumbers} {κ mm cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM},
      𝔫.rM = rM → 𝔫.F.cGam ≤ cΓ → 𝔫.γ ≤ γ₀ → 𝔫.εf ≤ εc → 0 < cloc → 𝒢.IsTorus →
      CovNumbers P₀ ν B₃ mM m R a₆ c₀ ac α₀ α₁ r 𝒢.D.ε₁ →
      ∀ {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      (∀ j, (𝒞.T j).IsFull) → 𝒢.D.U = (fun _ _ => 1) →
      (∀ 𝒞' : StepCouplings ρ 𝒢 α₀ α₁ E₀, 𝒞'.g = 𝒞.g → ∀ (D : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W) (h : B₃ * D.ε₁ ≤ cloc),
        BgArgs 𝒢.OD 𝒞'.T D.U → ∃ X' : FluctStep 𝔫 (𝒢.withD D h) (𝒞'.withD D h), X'.cut = X.cut) →
      ∀ {χ₀ : ℝ → ℝ}, (∀ b, X.cut.χ b = χ₀) → (∀ᵐ t ∂(volume : Measure ℝ), 0 < t → ContinuousAt χ₀ t) → X.SpaceRadii 𝒢.Q.Br α₀ α₁ → mm / 2 ≤ α₀ →
      (∃ ε : ℝ, 0 < ε ∧ ∀ (rr : TorusIsometry 𝒢.S (n + 1)) W, SmallMin hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) 𝒢.step.lt_k ε W →
        ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br) (isometryConfig 𝒢.S rr W) z =
          ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br) W z) →
      GainTheorem X 𝒱 ∧ SelfReps 𝒢 α₀ α₁ := by
  obtain ⟨c₁, g₁, hc₁, hg₁, H₁⟩ := gain_termsOn G hG hGc hconn hN R₀ hR₀ P₀ hP₀ hh hPG
  obtain ⟨c₂, hc₂, g₂, hg₂, H₂⟩ := new_eq_of_terms hG hGc hconn hN R₀ hR₀ P₀ hP₀ hh hPG
  refine ⟨min c₁ c₂, min g₁ g₂, lt_min hc₁ hc₂, lt_min hg₁ hg₂, ?_⟩
  intro aV0 aV1 B₃ εBF hB₃ hData rM hrM hrMG
  obtain ⟨m₁, R₁, a₁, c₀, ac, ha₁, hc₀, hac, H₁⟩ := H₁ hB₃ hData hrM hrMG
  obtain ⟨m₂, R₂, a₂, ha₂, H₃⟩ := smallMin_selfReps G hG hGc hconn R₀ P₀ hP₀ hB₃ hData
  refine ⟨max m₁ m₂, max R₁ R₂, min a₁ a₂, c₀, ac, lt_min ha₁ ha₂, hc₀, hac, fun r hr => ?_⟩
  obtain ⟨εc, hεc, H₁⟩ := H₁ r hr
  refine ⟨εc, hεc, ?_⟩
  intro ν κ mm cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 hrM' hcG hγ hεf hcl hT hNum 𝒞 X 𝒱 hful hDU hEx χ₀ hχ hχc hR hmm hcov
  refine ⟨?_, H₃ 𝒱 hcl hT (hNum.mono (le_max_right _ _) (le_max_right _ _) (min_le_right _ _) le_rfl le_rfl) hmm⟩
  replace hNum := hNum.mono (le_max_left _ _) (le_max_left _ _) (min_le_left _ _) le_rfl le_rfl
  intro E₁ a 𝒞₁ 𝒞c hE₁ ha ha1 hE hd href h1 hg hβ hterm hag ε₁ hε₁ hbg
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  have hEc : 0 ≤ a * E₁ := (mul_pos ha hE₁).le
  have h0 : E₁ + |(0 : ℝ)| * (a * E₁) ≤ E₀ := by rw [abs_zero, zero_mul, add_zero]; linarith only [hE, hE₁]
  -- the step with the restriction of the first family
  have hbgU : BgArgs 𝒢.OD (𝒞₁.line 𝒞c hE₁ hEc hd href 0 h0).T 𝒢.D.U := fun j Y z _ => by
    rw [hDU]
    exact (𝒞₁.T j).dom.trivial_arg Y
  let X₀ : FluctStep 𝔫 𝒢 (𝒞₁.line 𝒞c hE₁ hEc hd href 0 h0) := X.withC _ hg hbgU
  let X₁ : FluctStep 𝔫 𝒢 (𝒞₁.line 𝒞c hE₁ hEc hd href 1 h1) := X₀.withC _ rfl X₀.bgArgs
  have hR₀' : X₀.SpaceRadii 𝒢.Q.Br α₀ α₁ := ⟨hR.pos₀, hR.pos₁, hR.sum, hR.seven, hR.three, hR.five⟩
  have heq : ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → Z.Nonempty → ∀ q U A', PairSpaceRep (𝒢.Q.withBr 𝒢.Q.Br 𝒢.Q.one_le_Br) (n + 1) Z α₀ α₁ α₀ q U A' →
      PairArgs 𝒢.OD 𝒞₁.T Z q U → ∀ z, X.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br Z q z = X₀.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br Z q z := fun Z hZ hZn q U A' h hA =>
    H₂ X₀ X 𝒱 (hcG.trans (min_le_right _ _)) (hγ.trans (min_le_right _ _)) hNum.layer hNum.mesh hT.Λ (fun b b' => (hχ b').trans (hχ b).symm) hg.symm
      (fun j h1 h2 => (hβ j h1 h2).symm.trans (show 𝒞₁.β j = 𝒞₁.β j + 0 * 𝒞c.β j by rw [zero_mul, add_zero]))
      (fun j h1 h2 Y p hp z => (hterm j h1 h2 Y p hp z).symm.trans
        (show (𝒞₁.T j).E Y p z = (𝒞₁.T j).E Y p z + ((0 : ℝ) : ℂ) * (𝒞c.T j).E Y p z by rw [Complex.ofReal_zero, zero_mul, add_zero]))
      𝒢.Q.one_le_Br le_rfl hR₀' Z hZ hZn q U A' h hA (pairArgs_of_isFull _ hful _ _ _)
  have hsum : ∀ W, SmallMin hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) hj ε₁ W → SelfRep 𝒢 𝒢.Q.Br 𝒢.Q.one_le_Br α₀ α₁ W →
      ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br) W z =
        ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X₀.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br) W z := fun W hW hrep => by
    refine finsum_congr fun z => finsum_congr fun _ => finsum_congr fun Z => finsum_congr fun hZ => ?_
    obtain ⟨A', h⟩ := hrep Z hZ.1
    exact heq Z hZ.1 ⟨z, hZ.2⟩ _ _ A' h ((hbg W hW).pair subset_rfl) z
  obtain ⟨ε, hε, hcov⟩ := hcov
  obtain ⟨hreal, hT'⟩ := H₁ hrM' (hcG.trans (min_le_left _ _)) (hγ.trans (min_le_left _ _)) hεf hcl hT hNum 𝒞₁ 𝒞c hE₁ ha ha1 hE hd href h0 h1 X₀ 𝒱 hDU
    (fun 𝒞' hg' => hEx 𝒞' (hg'.trans hg)) hχ hχc hR₀' 𝒢.Q.one_le_Br le_rfl hR₀' hmm hNum.α₀_le hNum.α₁_le hag (lt_min hε₁ hε)
    (fun W hW => hbg W (hW.mono (min_le_left _ _))) fun W hW hrep rr hrW hrep' => by
      rw [← hsum _ (hW.mono (min_le_left _ _)) hrep, ← hsum _ (hrW.mono (min_le_left _ _)) hrep']
      exact hcov rr W (hW.mono (min_le_right _ _))
  refine ⟨X₁, rfl, fun h => ?_, fun {κr} hκ₁ hκ₂ h5 {𝔒} h𝔒 => ?_⟩
  · obtain ⟨ε', hε', hle, hre⟩ := hreal h
    refine realSums_of_im hε' fun W hW => ?_
    obtain ⟨hrep, him⟩ := hre W hW
    refine Eq.trans (congrArg Complex.im ?_) him
    refine finsum_congr fun z => finsum_congr fun _ => finsum_congr fun Z => finsum_congr fun hZ => ?_
    obtain ⟨A', h⟩ := hrep Z hZ.1
    exact congrArg (X₁.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br Z _ z - ·)
      (heq Z hZ.1 ⟨z, hZ.2⟩ _ _ A' h ((hbg W (hW.mono (hle.trans (min_le_left _ _)))).pair subset_rfl) z)
  · obtain ⟨T, hTE⟩ := hT' hκ₁ hκ₂ h5 h𝔒
    refine ⟨T, fun Z hZ hZn q U hq z => ?_⟩
    obtain ⟨A', h⟩ := h𝔒.rep Z hZ q U hq
    rw [hTE]
    exact congrArg (X₁.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br Z q z - ·) (heq Z hZ hZn q U A' h (h𝔒.pairArgs hZ hq) z).symm

end WalkFamilies
end CoreLean

end
