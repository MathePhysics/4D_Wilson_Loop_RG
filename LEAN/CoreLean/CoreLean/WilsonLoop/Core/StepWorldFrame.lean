module

public import CoreLean.WilsonLoop.Core.StepWorldStages
public import CoreLean.WilsonLoop.Core.SmallSystems

@[expose] public section

/-!
# The Frame of the Step on Densities from the Constants

The frame of the construction for a system of parameters and the constants of `StepWorldStages` (`ThresholdStage.frame`), the facts which are used of a system with a small coupling (`ThresholdStage.Facts`), and the groups of
numbers of `StepWorld` which follow from them (`oldTestsNumbers`, `splitNums`, `classNums`, `pairNums`, `newRNums`).
-/

open Set Filter MeasureTheory

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks
open DensityTerm.ComponentForm HistoryTests CoreTerm
open WalkFamilies.ActStep GridMaps

variable {N : ℕ} [NeZero N]

namespace ThresholdStage

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {κ : ℝ} {S : ActionStage G C.L κ C.eM} {D : ThresholdData} {κ₀ b : ℝ} (T : ThresholdStage S D κ₀ b)
  {op : ℕ → ROperationParams} {s₀ : ℝ} {nb : BaseNumbers}

/-- The bounds of the background in the layers. -/
def layerBound (s : StepNumbers) (k m l : ℕ) : ℝ :=
  4 * (C.L : ℝ) ^ 2 * S.K.B₃ * s.ε (min l k) + S.Cp * ∑ i ∈ Finset.Ico l m, (((C.L : ℝ) ^ 16) ^ (i - l - 1))⁻¹ * (S.O.C₁₂ * s.ε (min i k))

/-- The parameters of the pair spaces. -/
def pd (S : ActionStage G C.L κ C.eM) : PairSpaceParams N C G := (exists_pairSpaceParams (C := C) S.L_eq.symm S.good S.A (S.A_eq.2.1 ▸ S.ϱ_eq) S.L49 S.threshold_le).choose

/-- **The constants of the densities**, with the data `op` of the operations `𝐑` of all orders and
the number `s₀` of the backgrounds of the boxes, which the histories read at the relic regions
(Core, `def:history`(iii)(c)). They are fixed before the steps (Core, `def:admissible`), so they are
parameters here. -/
def consts (s : StepNumbers) (hα : ∀ i ≤ C.k, 0 < s.α₀ i ∧ 0 < s.α₁ i) (op : ℕ → ROperationParams)
    (s₀ : ℝ) : DensityConstants C G where
  r := S.r
  hr := S.hr
  hG := S.hG
  minimiser := S.K
  eMc := S.eMc
  heMc := (by have := S.eMc_le; omega : S.eMc ≤ C.eM).trans C.eM_le_mT
  eMc_add_two_le := by have := S.eMc_le; omega
  L_mul_R₂_add_one_mul_M₁_le := S.L_mul_le
  κs := s.κs
  ε j := ENNReal.ofReal (s.ε j)
  ϑ j := ENNReal.ofReal (s.ϑ j)
  𝔱 := TransportRule.mean C.toScales S.hr S.hG
  κ := κ
  E₀ := S.E₀
  ᾱ₀ := S.ᾱ₀
  ᾱ₁ := S.ᾱ₁
  Ec j := T.E₀c * s.ĝ j ^ (κ₀ - 4)
  α₀ := s.α₀
  α₁ := s.α₁
  fR := T.fR
  ϱ j := s.ĝ (min j C.k) ^ κ₀
  B₀ := T.B₀
  rotationRadius := s.turnRadius C.k T.cθ
  boundaryFieldRadius := s.bdFieldRadius C.k T.ch
  collection :=
    { ρ₀ := fun i => s.α₀ (min i C.k) / T.f
      ρ₁ := fun i => s.α₁ (min i C.k) / T.f
      ρ₂ := fun i => T.cρ * (s.α₀ (min i C.k) / T.f)
      θ := 1 / 2
      ρbar₀ := T.r₀
      ρbar₁ := T.r₁
      ρbar₂ := T.cD * T.r₀
      ρ₀_pos := fun i => div_pos (hα _ (min_le_right _ _)).1 T.f_pos
      ρ₁_pos := fun i => div_pos (hα _ (min_le_right _ _)).2 T.f_pos
      ρ₂_pos := fun i => mul_pos T.cρ_pos (div_pos (hα _ (min_le_right _ _)).1 T.f_pos)
      θ_mem := ⟨le_rfl, by norm_num⟩
      ρbar₀_pos := T.r₀_pos
      ρbar₁_pos := T.r₁_pos
      ρbar₂_pos := mul_pos T.cD_pos T.r₀_pos }
  op := op
  boxSmallness := s₀

/-- The radii of the pairs of the constructions. -/
abbrev rad (s : StepNumbers) : StepRadii := s.radii C.k T.f T.cρ (1 / 2) (1 / 8) T.CJ T.Cα (T.cr / (32 * T.Kτ)) (32 * T.Kτ)

theorem Kτ_pos : 0 < T.Kτ := T.Kτ_eq ▸ zero_lt_one.trans_le S.roots.2.1

theorem one_le_Kreg : 1 ≤ 32 * T.Kτ := by
  have h : 1 ≤ T.Kτ := T.Kτ_eq ▸ S.roots.2.1
  linarith only [h]

/-- The bounds of the currents of the gauge fields of the pairs in the layers, `32K_τ` times the numbers `reg`. -/
def regJ (s : StepNumbers) (l : ℕ) : ℝ := T.cr * (s.α₀ (min l C.k) / T.f)

theorem Kreg_mul_reg (s : StepNumbers) (l : ℕ) : (T.rad s).Kreg * (T.rad s).reg l = T.regJ s l := by
  have h : 32 * T.Kτ ≠ 0 := (mul_pos (by norm_num) T.Kτ_pos).ne'
  show 32 * T.Kτ * (T.cr / (32 * T.Kτ) * (s.α₀ (min l C.k) / T.f)) = T.cr * (s.α₀ (min l C.k) / T.f)
  rw [← mul_assoc, mul_div_cancel₀ _ h]

/-- The bounds of the currents are at most the radii `ρ₁`. -/
theorem regJ_le_ρ₁ {s : StepNumbers} (hv : (T.rad s).IsValid N C.L) (l : ℕ) : T.regJ s l ≤ (T.rad s).ρ₁ l := by
  have h1 := mul_le_mul_of_nonneg_left (hv.ρ₀_le l) T.cr_pos.le
  have h2 := mul_le_mul_of_nonneg_right T.cr_Cα (hv.ρ₁_nonneg l)
  change T.cr * (T.rad s).ρ₀ l ≤ T.cr * (T.Cα * (T.rad s).ρ₁ l) at h1
  change T.cr * (T.rad s).ρ₀ l ≤ _
  linarith only [h1, h2]

/-- The classes of families of the relic terms, which are given in advance. -/
abbrev _root_.CoreLean.WilsonLoop.RelicClasses (N : ℕ) (C : CubeSystem) : Type := (m : ℕ) → (Y : Finset (Site C.size)) → Set (PolydiscFamily (PairOn N Y × (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin m → Form1 N C.size)))

/-- **The spaces of the densities.** -/
def spaces (s : StepNumbers) (𝓕 : RelicClasses N C) (nb : BaseNumbers) : DensitySpaces N C where
  pairs j Y a₀ a₁ := pairSpace (pd S) j Y a₀ a₁ a₀
  layerPairs j Ω Y a₀ a₁ := layerPairSpace (pd S) Ω j Y a₀ a₁
  derivedOver j hj := torusOver (.torus C.toScales C.eM C.eM_le_mT 27 C.k le_rfl) hj
    (orbitOver ((pd S).setting.pair.transport (DomainSeq.torus C.toScales C.eM C.eM_le_mT 27 C.k le_rfl).toSeqDom rfl rfl (pd S).setting.pair.mc_le) (T.rad s) T.r₀ T.r₁ T.cD
      (stepRoots S.hG (DomainSeq.torus C.toScales C.eM C.eM_le_mT 27 C.k le_rfl).toSeqDom (fun l => T.Kα * s.ε (min l C.k)) (rootBases S.K S.hr S.hG nb (T.rad s).Kreg (T.rad s).reg (.torus C.toScales C.eM C.eM_le_mT 27 C.k le_rfl)))
      (stepRoots S.hG (DomainSeq.torus C.toScales C.eM C.eM_le_mT 27 C.k le_rfl).toSeqDom (fun l => T.Kα * s.ε (min l C.k)) (rootBases S.K S.hr S.hG nb (T.rad s).Kreg (T.rad s).reg (.torus C.toScales C.eM C.eM_le_mT 27 C.k le_rfl))) j S.ᾱ₀ S.ᾱ₁)
  relicFamilies := 𝓕
  relicNumber q := relicCount C s.ĝ q.1

/-- **The frame of the construction**, for a given reference length `ℓr` of the coefficients, the
data `op` of the operations and the number `s₀` of the backgrounds of the boxes (Core,
`def:admissible`, `def:history`(iii)(c)). -/
def frame (s : StepNumbers) (hα : ∀ i ≤ C.k, 0 < s.α₀ i ∧ 0 < s.α₁ i)
    (𝓕 : RelicClasses N C) (ℓr : ℝ)
    (op : ℕ → ROperationParams) (s₀ : ℝ) (nb : BaseNumbers) : StepFrame C G where
  c := T.consts s hα op s₀
  Sp := T.spaces s 𝓕 nb
  s := s
  Pd := pd S
  R₁ := 27
  D₀ := .torus C.toScales C.eM C.eM_le_mT 27 C.k le_rfl
  ρ := T.rad s
  r₀ := T.r₀
  r₁ := T.r₁
  cD := T.cD
  αr l := T.Kα * s.ε (min l C.k)
  Da := T.Da
  θmv m := T.cmv * s.α₀ (min m C.k)
  τr := T.regJ s
  K₁ := T.K₁
  K₂ := T.K₂
  δd j := 2 * (C.L : ℝ) ^ 2 * (1 + s.κs) * s.ε j
  lay := layerBound (S := S) s C.k
  layNew := layerBound (S := S) s C.k
  ref := S.ref
  ℓr := ℓr
  nb := nb

theorem pd_spec (S : ActionStage G C.L κ C.eM) : (pd S).setting.pair.P.SameNumbers S.P₀ ∧ (pd S).setting.pair.βd = S.A.βd ∧ (pd S).setting.pair.layer = S.A.layer ∧ (pd S).setting.pair.block = S.A.block ∧
    (pd S).setting.pair.mc = S.A.mc ∧ (pd S).setting.pair.κ₁ = S.A.κ₁ ∧ (pd S).setting.pair.Br = S.A.Br ∧ (pd S).β = 1 / 4 := (exists_pairSpaceParams (C := C) S.L_eq.symm S.good S.A (S.A_eq.2.1 ▸ S.ϱ_eq) S.L49 S.threshold_le).choose_spec

theorem frame_isFor (s : StepNumbers) (hα : ∀ i ≤ C.k, 0 < s.α₀ i ∧ 0 < s.α₁ i)
    (𝓕 : RelicClasses N C) (ℓr : ℝ) : (T.frame s hα 𝓕 ℓr op s₀ nb).IsFor s κ κ₀ T.E₀c T.cθ T.ch where
  s_eq := rfl
  κ_eq := rfl
  κs_eq := rfl
  ε_eq _ _ := rfl
  ϑ_eq _ _ := rfl
  α₀_eq _ _ := rfl
  α₁_eq _ _ := rfl
  ϱ_eq _ hj := by show s.ĝ (min _ C.k) ^ κ₀ = _; rw [min_eq_left hj]
  Ec_eq _ _ := rfl
  rotation_eq _ := rfl
  field_eq _ := rfl
  pairs_eq _ _ _ _ := rfl
  layerPairs_eq _ _ _ _ _ := rfl
  derivedOver_eq _ _ := rfl

/-- **What the construction uses of a system with a small coupling.** -/
structure Facts (s : StepNumbers) : Prop where
  pos : ∀ j ≤ C.k, 0 < s.ĝ j ∧ 0 < s.g j ∧ 0 < s.ε j ∧ 0 < s.ϑ j ∧ 0 < s.α₀ j ∧ 0 < s.α₁ j
  le : ∀ j ≤ C.k, s.ĝ j ≤ T.τ ∧ s.ε j ≤ T.τ ∧ s.ϑ j ≤ T.τ ∧ s.α₀ j ≤ T.τ ∧ s.α₁ j ≤ T.τ
  mono : ∀ i j, i ≤ j → j ≤ C.k → s.ε i ≤ s.ε j
  double : ∀ j < C.k, s.ε (j + 1) ≤ 2 * s.ε j
  R_ge : ∀ j ≤ C.k, T.Rm ≤ C.R j
  field : ∀ i, 1 ≤ i → i ≤ C.k → S.Cb * S.cb * Real.exp (-(S.δb * (C.M₂ * C.R i))) < s.bdFieldRadius C.k T.ch i / 2
  thr : ∀ n < C.k, 5 * (c11n S.𝔫.cA (2 * S.E₀) κ C.L ((C.L : ℝ) ^ C.eM) S.𝔫.C₁₀ S.𝔫.q * (5 / 3 * s.ϑ n)) ≤ PolymerGrid.c7 * Real.exp (-3 * (5 / 4 * κ)) ∧
    Real.exp (-(5 / 3 * s.ϑ n / s.g n) ^ 2 / c11n S.𝔫.cA (2 * S.E₀) κ C.L ((C.L : ℝ) ^ C.eM) S.𝔫.C₁₀ S.𝔫.q) ≤ 5 / 3 * s.ϑ n
  thr_sharp : ∀ n < C.k, 2 ^ 11 * epsHm S.𝔫.cA (2 * S.E₀) ((1 + 2 ^ 11 * ((C.L : ℝ) ^ C.eM) ^ 8 * (3 / 5 * (5 / 3 * s.ϑ n / s.g n)) ^ 2) * (S.𝔫.C₁₀ * (5 / 3 * s.ϑ n) * ((C.L : ℝ) ^ C.eM) ^ S.𝔫.q))
    κ C.L ((C.L : ℝ) ^ C.eM) (3 / 5 * (5 / 3 * s.ϑ n / s.g n)) 0 ≤ PolymerGrid.c7 * Real.exp (-(15 / 4 * κ))
  created : T.created.HasNums s C S.hG
  sets : ∀ n < C.k, ∀ {S' : SeqDom}, S'.L = C.L → S'.mM = C.eM → SetsInSpaces N S' n S.mB (21 * S.R₀.L) S.c₅ S.cdl S.Crm (T.rad s) (T.regJ s)
    (T.fR / 4 * s.α₀ (n + 1)) (T.fR / 4 * s.α₁ (n + 1)) (T.cρ * (s.α₀ n / T.f) / 2)
  γ_half : ∀ j ≤ C.k, 1 ≤ logInv (s.ĝ j)
  depth : ∀ j n, j ≤ n → n ≤ C.k → ∀ {R : CollectionRadii}, R.ρ₀ j = s.α₀ j / T.f → R.ρ₁ j = s.α₁ j / T.f → R.ρ₂ j = T.cρ * R.ρ₀ j → n - j < R.depth C j →
    ((n - j : ℕ) : ℝ) ≤ Real.log (2 * R.depthConstant D C T.f T.cρ ^ 2 * (s.ĝ n)⁻¹ ^ 2) / Real.log C.L
  mono_α : ∀ i j, i ≤ j → j ≤ C.k → s.α₀ i ≤ s.α₀ j ∧ s.α₁ i ≤ s.α₁ j
  valid : (T.rad s).IsValid N C.L
  ε_le : ∀ j ≤ C.k, T.Kε * s.ε j ≤ s.α₀ j
  turn : ∀ i, (0 < s.turnRadius C.k T.cθ i ∧ s.turnRadius C.k T.cθ i ≤ 1) ∧ 0 < s.bdFieldRadius C.k T.ch i ∧ s.bdFieldRadius C.k T.ch i ≤ 1
  Ec_le : ∀ j ≤ C.k, T.E₀c * s.ĝ j ^ (κ₀ - 4) ≤ 1
  Ec_mono : ∀ i j, i ≤ j → j ≤ C.k → s.ĝ i ≤ s.ĝ j
  ϱ_le : ∀ j ≤ C.k, s.ĝ j ^ κ₀ ≤ 1
  collected : ∀ {c : CollectionRadii}, (∀ i ≤ C.k, c.ρ₀ i = s.α₀ i / T.f) → (∀ i ≤ C.k, c.ρ₁ i = s.α₁ i / T.f) → (∀ i ≤ C.k, c.ρ₂ i = T.cρ * c.ρ₀ i) →
      2 ^ 11 * (2 ^ (6 * 2 ^ 10) + 1) * Real.exp (24 * κ) * c.depthConstant D C T.f T.cρ ^ 4 ≤ T.E₀c → ∀ n, n + 1 ≤ C.k →
        (∑ j : Fin n, if (j + 1 : ℕ) + c.depth C (j + 1) = n + 1 then collectedConst C κ (c.depth C) (fun j => s.ĝ j ^ κ₀) (j + 1) else 0) ≤ T.E₀c * s.ĝ (n + 1) ^ (κ₀ - 4) / 2
  weight : ∀ n < C.k, exists_stepTermIntegrand_eq_weight_smul.choose * (s.bdFieldRadius C.k T.ch (n + 1) / 2) ≤ s.ϑ n

/-- The bound of the collar in the exponentials. -/
theorem exp_tail_le {s : StepNumbers} (hF : T.Facts s) {n : ℕ} (hn : n < C.k) {δ : ℝ} (hδ : 0 ≤ δ) : Real.exp (-(δ * C.M₂ * C.R (n + 1))) ≤ Real.exp (-(δ * T.Rm)) := by
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have h1 : (T.Rm : ℝ) ≤ C.R (n + 1) := by exact_mod_cast hF.R_ge (n + 1) hn
  have h2 : (1 : ℝ) ≤ C.M₂ := by exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero _ C.L_pos.ne')
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h2)) hδ

section Numbers

variable {s : StepNumbers} (hF : T.Facts s) {γ : ℝ} {hγ : 0 < γ} (hs : s.IsAdmissible { D with γ := γ, γ_pos := hγ } C)

include hF in
theorem tailBound_le {n : ℕ} (hn : n < C.k) {c : ℝ} (hc : 0 ≤ c) (h : c * S.O.C₁₂ * Real.exp (-(S.O.δ₂ * T.Rm) / 4) ≤ D.A₁ / D.A₀) : c * S.O.tailBound C (n + 1) ≤ D.A₁ / D.A₀ := by
  refine le_trans ?_ h
  have h1 := T.exp_tail_le hF hn (div_nonneg S.O.δ₂_pos.le (by norm_num : (0 : ℝ) ≤ 4))
  rw [OldTestsConstants.tailBound, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc S.O.C₁₂_nonneg)
  rwa [show -(S.O.δ₂ / 4 * C.M₂ * C.R (n + 1)) = -(S.O.δ₂ * C.M₂ * C.R (n + 1)) / 4 by ring, show -(S.O.δ₂ / 4 * T.Rm) = -(S.O.δ₂ * T.Rm) / 4 by ring] at h1

include hF hs in
/-- **The numbers of the old tests.** -/
theorem oldTestsNumbers (hα : ∀ i ≤ C.k, 0 < s.α₀ i ∧ 0 < s.α₁ i) (hκs : s.κs ≤ 1 / 4)
    (hM₂ : S.eMc ≤ C.eM₂) {n : ℕ} (hn : n < C.k) :
    (T.consts s hα op s₀).historyTests.OldTestsNumbers S.O n := by
  have hA₀ := D.A₀_pos
  have hA₁ := D.A₁_pos
  have hε := (hF.pos n hn.le).2.2.1
  have hϑ : s.ϑ n = D.A₁ / D.A₀ * s.ε n := hs.ϑ_eq n hn.le
  have hτ := (hF.le n hn.le).2.1
  refine ⟨hM₂, hs.κs_pos, hκs, ENNReal.ofReal_pos.2 hε, ENNReal.ofReal_pos.2
      (hF.pos n hn.le).2.2.2.1, ?_, ?_, ?_, ?_, T.Rm_ge.trans (hF.R_ge _ hn), ?_⟩
  · show ENNReal.ofReal (s.ϑ n) ≤ ENNReal.ofReal S.O.c₈ * ENNReal.ofReal (s.ε n)
    rw [← ENNReal.ofReal_mul S.O.c₈_pos.le, hϑ]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ((div_le_iff₀ hA₀).2 ?_) hε.le)
    exact T.A₁_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hA₀.le)
  · show ENNReal.ofReal (s.ε n) ≤ 2 * ENNReal.ofReal (s.ε (n + 1))
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 from (ENNReal.ofReal_ofNat 2).symm, ← ENNReal.ofReal_mul zero_le_two]
    have h1 := hF.mono n (n + 1) (Nat.le_succ n) hn
    exact ENNReal.ofReal_le_ofReal (by linarith only [h1, hε])
  · show ENNReal.ofReal (s.ε (n + 1)) ≤ 2 * ENNReal.ofReal (s.ε n)
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 from (ENNReal.ofReal_ofNat 2).symm, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (hF.double n hn)
  · show 2 * ENNReal.ofReal (s.ε n) ≤ _
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 from (ENNReal.ofReal_ofNat 2).symm, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hτ zero_le_two).trans T.τ_le_c₈)
  · show ENNReal.ofReal (S.O.tailBound C (n + 1)) * ENNReal.ofReal (s.ε n) ≤ ENNReal.ofReal (s.ϑ n)
    rw [← ENNReal.ofReal_mul (S.O.tailBound_nonneg C _), hϑ]
    have h1 := T.tailBound_le hF hn zero_le_one (by rw [one_mul]; exact T.Rm_const)
    rw [one_mul] at h1
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1 hε.le)

/-- **The numbers of the choice of the regions of a step.** -/
def splitNums (hF : T.Facts s) (hs : s.IsAdmissible { D with γ := γ, γ_pos := hγ } C) (hα : ∀ i ≤ C.k, 0 < s.α₀ i ∧ 0 < s.α₁ i) (𝓕 : RelicClasses N C) (ℓr : ℝ) (hκs : s.κs ≤ 1 / 4) (hM₂ : S.eMc ≤ C.eM₂)
    (hMM : (C.L + 9) * C.M₂ ≤ C.M) (E : DomainSeq C.toScales C.eM C.eM_le_mT 27) {n : ℕ}
        (hn : n < C.k) : SplitNums ((T.frame s hα 𝓕 ℓr op s₀ nb).withSeq E) S.O S.B (min (min
        (min S.K.a₁v S.cb) (min S.cr S.cd)) S.cs) n := by
  have hA₀ := D.A₀_pos
  have hA₁ := D.A₁_pos
  have hκ0 := hs.κs_pos
  have hε := (hF.pos n hn.le).2.2.1
  have hϑ0 := (hF.pos n hn.le).2.2.2.1
  have hϑ : s.ϑ n = D.A₁ / D.A₀ * s.ε n := hs.ϑ_eq n hn.le
  have hτ := (hF.le n hn.le).2.1
  have hC₁₂ := S.C₁₂_pos
  have hL1 : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
  have v := T.τ_dev
  have eε : ∀ j ≤ C.k, (ENNReal.ofReal (s.ε j)).toReal = s.ε j := fun j hj => ENNReal.toReal_ofReal (hF.pos j hj).2.2.1.le
  have hC : S.O.C₁₂ * s.ε n ≤ S.O.C₁₂ * T.τ := mul_le_mul_of_nonneg_left hτ hC₁₂.le
  have hq : 0 ≤ 2 * (C.L : ℝ) ^ 2 * (1 + s.κs) := mul_nonneg (by positivity) (by linarith only [hκ0])
  refine
    { a₈ := T.a₈, ε := s.ε n
      hyp := ⟨⟨T.oldTestsNumbers hF hs hα hκs hM₂ hn, (hF.pos n hn.le).2.1, ?_, T.a₈_le⟩, ?_, ?_⟩
      ε_le := le_rfl
      le_c₈ := by have h := T.τ_le_c₈; linarith only [h, hτ, hε]
      tail_le := ?_, numbers := ⟨ENNReal.ofReal_le_ofReal ((hF.le n hn.le).2.2.1.trans T.τ_cbc), hMM, ?_, ?_⟩, threshold := ?_, data_le := ?_, bare_le := ?_, layer_le := fun j hj => ?_
      le_layer := fun h => by subst h; exact le_rfl
      region_nonneg := mul_nonneg T.K₁_nonneg hϑ0.le
      region_le := ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hϑ0.le T.K₁_le)
      outer_le := ?_ }
  · show ENNReal.ofReal S.O.C₁₂ * ENNReal.ofReal (s.ε n) ≤ _
    rw [← ENNReal.ofReal_mul hC₁₂.le]
    exact ENNReal.ofReal_le_ofReal (hC.trans (v.trans ((min_le_right _ _).trans (min_le_left _ _))))
  · show ENNReal.ofReal S.O.C₁₂ * ENNReal.ofReal (s.ε n) ≤ _
    rw [← ENNReal.ofReal_mul hC₁₂.le]
    exact ENNReal.ofReal_le_ofReal (hC.trans (v.trans ((min_le_right _ _).trans (min_le_right _ _))))
  · show ENNReal.ofReal (2 * (1 + s.κs)) * ENNReal.ofReal (s.ε n) ≤ _
    rw [← ENNReal.ofReal_mul (by linarith only [hκ0])]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul (by linarith only [hκs]) hτ hε.le (by norm_num)).trans T.τ_mean)
  · show ENNReal.ofReal (S.O.tailBound C (n + 1) * s.ε n) ≤ ENNReal.ofReal (s.ϑ n)
    have h1 := T.tailBound_le hF hn zero_le_one (by rw [one_mul]; exact T.Rm_const)
    rw [one_mul] at h1
    rw [hϑ]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1 hε.le)
  · show ENNReal.ofReal (S.B.C₁₃ * (S.B.C₁₃ * s.ε n * Real.exp (-(S.O.δ₂ * C.M₂ * C.R (n + 1))))) ≤ ENNReal.ofReal (s.ϑ n)
    have h1 := T.exp_tail_le hF hn S.O.δ₂_pos.le
    have h2 : 0 ≤ S.B.C₁₃ * S.B.C₁₃ := mul_self_nonneg _
    rw [hϑ, show S.B.C₁₃ * (S.B.C₁₃ * s.ε n * Real.exp (-(S.O.δ₂ * C.M₂ * C.R (n + 1)))) = S.B.C₁₃ * S.B.C₁₃ * Real.exp (-(S.O.δ₂ * C.M₂ * C.R (n + 1))) * s.ε n by ring]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h1 h2).trans T.Rm_field) hε.le)
  · show ENNReal.ofReal (12 * (S.O.tailBound C (n + 1) * s.ε n)) ≤ ENNReal.ofReal (s.ϑ n)
    have h1 := T.tailBound_le hF hn (by norm_num : (0 : ℝ) ≤ 12) T.Rm_tail
    rw [hϑ, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1 hε.le)
  · show ENNReal.ofReal (s.ϑ n) ≤ ENNReal.ofReal (Real.pi / 2 * (S.O.C₁₂ * (ENNReal.ofReal (s.ε n)).toReal))
    rw [eε n hn.le, hϑ, ← mul_assoc]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ((div_le_iff₀ hA₀).2 ?_) hε.le)
    exact T.A₁_le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hA₀.le)
  · refine le_trans ?_ T.τ_data
    show 2 * (C.L : ℝ) ^ 2 * (1 + s.κs) * s.ε n ≤ _
    calc 2 * (C.L : ℝ) ^ 2 * (1 + s.κs) * s.ε n ≤ 2 * (C.L : ℝ) ^ 2 * (1 + 1 / 4) * T.τ := by gcongr
      _ = 5 / 2 * (C.L : ℝ) ^ 2 * T.τ := by ring
  · show 2 * (ENNReal.ofReal (s.ε 0)).toReal ≤ 2 * (C.L : ℝ) ^ 2 * (1 + s.κs) * s.ε n
    rw [eε 0 (Nat.zero_le _)]
    have h1 := hF.mono 0 n (Nat.zero_le _) hn.le
    have h2 : (1 : ℝ) * 1 ≤ (C.L : ℝ) ^ 2 * (1 + s.κs) := mul_le_mul hL1 (by linarith only [hκ0]) zero_le_one (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 hε.le
    rw [mul_assoc 2, mul_assoc 2]
    linarith only [h1, h3]
  · show 2 * (C.L : ℝ) ^ 2 * (1 + s.κs) * s.ε j ≤ 2 * (C.L : ℝ) ^ 2 * (1 + s.κs) * s.ε n
    exact mul_le_mul_of_nonneg_left (hF.mono j n hj hn.le) hq
  · show Real.pi / 2 * (S.O.C₁₂ * (ENNReal.ofReal (s.ε n)).toReal) + (ENNReal.ofReal (s.ϑ n)).toReal ≤ T.K₂ * s.ϑ n
    rw [eε n hn.le, ENNReal.toReal_ofReal hϑ0.le]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right T.K₂_ge hϑ0.le)
    rw [hϑ]; field_simp; ring

include hF in
/-- **The bounds of the background in the layers** against the thresholds of the roots. -/
theorem layerBound_le {m l i : ℕ} (hm : m ≤ C.k) (hli : l ≤ i) (him : i ≤ m) :
    layerBound (S := S) s C.k m i * (C.spacing 0 / C.spacing i) ^ 2 ≤ T.Kα * s.ε (min l C.k) * (C.spacing 0 / C.spacing l) ^ 2 := by
  have hi := him.trans hm
  have h0 : ∀ j ≤ C.k, 0 ≤ s.ε j := fun j hj => (hF.pos j hj).2.2.1.le
  have hL49 : (49 : ℝ) ≤ C.L := by exact_mod_cast S.L49.trans_eq S.L_eq.symm
  have hL0 : (0 : ℝ) < C.L := by linarith only [hL49]
  have hΛ : (4 : ℝ) ≤ (C.L : ℝ) ^ 16 := by linarith only [hL49, le_self_pow₀ (by linarith only [hL49] : (1 : ℝ) ≤ C.L) (by norm_num : 16 ≠ 0)]
  have h1 := sum_layer_weights_le h0 hF.double hΛ him hm
  have hCp := S.isLayerPlaq.2.1
  have h2 : layerBound (S := S) s C.k m i ≤ T.Kα * s.ε i := by
    rw [layerBound, min_eq_left hi]
    have e : ∑ j ∈ Finset.Ico i m, (((C.L : ℝ) ^ 16) ^ (j - i - 1))⁻¹ * (S.O.C₁₂ * s.ε (min j C.k)) = S.O.C₁₂ * ∑ j ∈ Finset.Ico i m, (((C.L : ℝ) ^ 16) ^ (j - i - 1))⁻¹ * s.ε j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [min_eq_left ((Finset.mem_Ico.1 hj).2.le.trans hm)]; ring
    rw [e]
    calc _ ≤ 4 * (C.L : ℝ) ^ 2 * S.K.B₃ * s.ε i + S.Cp * (S.O.C₁₂ * (8 * s.ε i)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 S.O.C₁₂_nonneg) hCp.le)
      _ = (4 * (C.L : ℝ) ^ 2 * S.K.B₃ + 8 * (S.Cp * S.O.C₁₂)) * s.ε i := by ring
      _ ≤ T.Kα * s.ε i := mul_le_mul_of_nonneg_right T.Kα_ge (h0 i hi)
  have h3 : s.ε i * (C.spacing 0 / C.spacing i) ^ 2 ≤ s.ε l * (C.spacing 0 / C.spacing l) ^ 2 := by
    refine mul_sq_le_of_double hF.double (q := fun j => (C.spacing 0 / C.spacing j) ^ 2) (fun j => sq_nonneg _) (fun j => ?_) h0 hli hi
    have e1 : C.spacing 0 / C.spacing (j + 1) = C.spacing 0 / C.spacing j * (C.L : ℝ)⁻¹ := by
      rw [C.spacing_div_spacing, C.spacing_div_spacing, ← zpow_neg_one, ← zpow_add₀ hL0.ne']
      congr 1; push_cast; ring
    have e2 : 2 * ((C.L : ℝ)⁻¹) ^ 2 ≤ 1 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      have h4 := le_self_pow₀ (by linarith only [hL49] : (1 : ℝ) ≤ C.L) (by norm_num : 2 ≠ 0)
      linarith only [h4, hL49]
    show 2 * (C.spacing 0 / C.spacing (j + 1)) ^ 2 ≤ (C.spacing 0 / C.spacing j) ^ 2
    rw [e1, mul_pow, mul_left_comm]
    exact mul_le_of_le_one_right (sq_nonneg _) e2
  rw [min_eq_left (hli.trans hi), mul_assoc]
  exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left h3 T.Kα_pos.le))

end Numbers

theorem seqAgree (s : StepNumbers) (hα : ∀ i ≤ C.k, 0 < s.α₀ i ∧ 0 < s.α₁ i) (𝓕 : RelicClasses N C)
    (ℓr : ℝ) (E : DomainSeq C.toScales C.eM C.eM_le_mT 27) : (T.frame s hα 𝓕 ℓr op s₀ nb).SeqAgree E :=
  ⟨S.ᾱ₀_pos, S.ᾱ₁_pos, fun _ hj => S.agree (T.frame s hα 𝓕 ℓr op s₀ nb).D₀.toSeqDom
      (T.frame s hα 𝓕 ℓr op s₀ nb).Q₀ S.L_eq rfl (pd_spec S).1 (pd S).setting.layer_ϱb.ge
      ((pd_spec S).2.2.2.2.1.trans S.A_eq.2.2.2.1) _ _ _ _ _ _ _ _ hj⟩

section Roots

variable {s : StepNumbers} (hF : T.Facts s) {γ : ℝ} {hγ : 0 < γ} (hs : s.IsAdmissible { D with γ := γ, γ_pos := hγ } C) (hα : ∀ i ≤ C.k, 0 < s.α₀ i ∧ 0 < s.α₁ i) (𝓕 : RelicClasses N C) (ℓr : ℝ)
  (E : DomainSeq C.toScales C.eM C.eM_le_mT 27)

include hF in
theorem αr_mono : Monotone (fun l => T.Kα * s.ε (min l C.k)) := fun i j hij =>
  mul_le_mul_of_nonneg_left (hF.mono _ _ (min_le_min_right _ hij) (min_le_right _ _)) T.Kα_pos.le

include hF in
theorem αr_pos (l : ℕ) : 0 < T.Kα * s.ε (min l C.k) := mul_pos T.Kα_pos (hF.pos _ (min_le_right _ _)).2.2.1

include hF in
theorem αr_le (l : ℕ) : T.Kα * s.ε (min l C.k) ≤ T.Kα * T.τ := mul_le_mul_of_nonneg_left (hF.le _ (min_le_right _ _)).2.1 T.Kα_pos.le

include hF in
/-- The numbers `reg` are positive. -/
theorem reg_pos (l : ℕ) : 0 < (T.rad s).reg l :=
  mul_pos (div_pos T.cr_pos (mul_pos (by norm_num) T.Kτ_pos)) (div_pos (hF.pos _ (min_le_right _ _)).2.2.2.2.1 T.f_pos)

include hF in
/-- The bounds of the currents are positive, and at most `K_τK_ατ`. -/
theorem regJ_pos (l : ℕ) : 0 < T.regJ s l := mul_pos T.cr_pos (div_pos (hF.pos _ (min_le_right _ _)).2.2.2.2.1 T.f_pos)

include hF in
theorem regJ_le (l : ℕ) : T.regJ s l ≤ T.Kτ * (T.Kα * T.τ) := by
  have h := (hF.pos _ (min_le_right l C.k)).2.2.2.2.1.le
  have h1 : s.α₀ (min l C.k) / T.f ≤ T.τ := (div_le_self h T.one_le_f).trans (hF.le _ (min_le_right l C.k)).2.2.2.1
  exact (mul_le_mul T.cr_le h1 (div_nonneg h T.f_pos.le) (mul_pos T.Kτ_pos T.Kα_pos).le).trans_eq (mul_assoc _ _ _)

include hF in
/-- The regularity of the critical fields leaves room for the smallest factor of the layers. -/
theorem critical_le (l : ℕ) : T.Kτ * (T.Kα * s.ε (min l C.k)) ≤ 1 / 16 * (T.rad s).reg l := by
  have h0 := (hF.pos _ (min_le_right l C.k)).2.2.1
  have h1 := mul_le_mul_of_nonneg_right T.Kε_ge h0.le
  have h2 := mul_le_mul_of_nonneg_left (hF.ε_le _ (min_le_right l C.k)) T.cr_pos.le
  have h32 : 0 < 32 * T.Kτ := mul_pos (by norm_num) T.Kτ_pos
  show _ ≤ 1 / 16 * (T.cr / (32 * T.Kτ) * (s.α₀ (min l C.k) / T.f))
  rw [div_mul_div_comm, ← mul_div_assoc, le_div_iff₀ (mul_pos h32 T.f_pos)]
  linarith only [h1, h2]

include hF in
/-- The bounds of the currents are small against the radii `ρ₀`. -/
theorem regJ_CJ_le (l : ℕ) : 16 * T.CJ * T.regJ s l ≤ (T.rad s).ρ₀ l := by
  have h := mul_le_mul_of_nonneg_right T.cr_CJ (div_pos (hF.pos _ (min_le_right l C.k)).2.2.2.2.1 T.f_pos).le
  show 16 * T.CJ * (T.cr * (s.α₀ (min l C.k) / T.f)) ≤ s.α₀ (min l C.k) / T.f
  linarith only [h]

include hF in
/-- The properties of the roots of the frame. -/
theorem roots_spec : (HasRegularRoots S.hG ((T.frame s hα 𝓕 ℓr op s₀ nb).withSeq E).roots (fun j =>
    (21 * S.R₀.L * C.L ^ S.mB : ℕ) * sp C.L C.k j) (T.regJ s)) ∧
    (∀ rt ∈ ((T.frame s hα 𝓕 ℓr op s₀ nb).withSeq E).roots, IsLayerRegular S.hG E.toSeqDom (T.rad s).Kreg (T.rad s).reg rt.P) ∧
    (∀ rt ∈ ((T.frame s hα 𝓕 ℓr op s₀ nb).withSeq E).criticalFields, IsLayerRegular S.hG E.toSeqDom (T.rad s).Kreg (fun l => 1 / 16 * (T.rad s).reg l) rt.P) ∧
    IsRootClass ((T.frame s hα 𝓕 ℓr op s₀ nb).withSeq E).Q₀ (T.rad s)
        ((T.frame s hα 𝓕 ℓr op s₀ nb).withSeq E).roots ∅ := by
  obtain ⟨-, -, -, H⟩ := S.roots
  have hc : ∀ l, S.Kroot * (T.Kα * s.ε (min l C.k)) ≤ 1 / 16 * (T.rad s).reg l := fun l => T.Kτ_eq ▸ T.critical_le hF l
  obtain ⟨h1, h2, h4, h3⟩ := H E.toSeqDom S.L_eq (T.αr_mono hF) (T.αr_pos hF 0).le ((T.αr_le hF C.k).trans T.root_le) (rootBases S.K S.hr S.hG nb (T.rad s).Kreg (T.rad s).reg E)
    T.one_le_Kreg fun l => (hc l).trans (mul_le_of_le_one_left (T.reg_pos hF l).le (by norm_num))
  have hJ : (fun l => (T.rad s).Kreg * (T.rad s).reg l) = T.regJ s := funext (T.Kreg_mul_reg s)
  have h0 : ∀ l, 0 ≤ 1 / 16 * (T.rad s).reg l := fun l => mul_nonneg (by norm_num) (T.reg_pos hF l).le
  refine ⟨hJ ▸ h1 (R₁ := 21 * S.R₀.L) (m₁ := S.mB) ?_, h2, fun r hr => ((h4 r hr).mono fun l _ => hc l).mono_const T.one_le_Kreg fun l _ => h0 l,
    h3 hF.valid fun l _ => (congrArg (16 * T.CJ * ·) (T.Kreg_mul_reg s l)).trans_le (T.regJ_CJ_le hF l)⟩
  have h5 := S.box_lt
  rw [← S.L_eq] at h5 ⊢
  have h6 : 1 * (21 * C.L * C.L ^ S.mB) ≤ C.L * (21 * C.L * C.L ^ S.mB) := Nat.mul_le_mul_right _ C.L_pos
  show 21 * C.L * C.L ^ S.mB ≤ 20 * C.L ^ C.eM
  omega

include hF in
/-- **The numbers of the class.** -/
theorem classNums (hsize : 20 * C.M * C.L ^ C.k < C.size) : ClassNums
    ((T.frame s hα 𝓕 ℓr op s₀ nb).withSeq E) where
  le_L := (by norm_num : 28 ≤ 49).trans (S.L49.trans_eq S.L_eq.symm)
  one_le_eM := by have := S.eMc_le; omega
  size := hsize
  valid := hF.valid
  valid_const := by
    have hr₁ : 0 ≤ T.r₁ := T.r₁_pos.le
    have hr : T.r₀ ≤ T.r₁ := (T.valid_const.ρ₀_le 0).trans_eq (one_mul T.r₁)
    have hC : max 1 (T.r₀ / T.r₁) = 1 := max_eq_left (div_le_one_of_le₀ hr hr₁)
    exact { T.valid_const with
      reg_nonneg := fun l => (T.reg_pos hF l).le
      one_le_Kreg := T.one_le_Kreg
      one_le_Cα := le_max_left 1 (T.r₀ / T.r₁)
      ρ₀_le := fun _ => hr.trans_eq ((congrArg (· * T.r₁) hC).trans (one_mul T.r₁)).symm
      step := (congrArg (fun t : ℝ => (13 + 3 * (1024 * (N : ℝ))) * T.CJ * t * T.cD) hC).trans_le T.valid_const.step }
  ᾱ₀_pos := S.ᾱ₀_pos
  ᾱ₁_pos := S.ᾱ₁_pos
  ᾱ₀_le := T.ᾱ₀_le
  ᾱ₁_le := T.ᾱ₁_le
  min_le := T.ᾱ_min
  cD_nonneg := T.cD_pos.le
  exp_le := by have h := S.pair_exp; rwa [← (pd_spec S).2.2.2.2.2.2.1] at h
  mono₀ := fun i j hij => div_le_div_of_nonneg_right (hF.mono_α _ _ (min_le_min_right _ hij) (min_le_right _ _)).1 T.f_pos.le
  mono₁ := fun i j hij => div_le_div_of_nonneg_right (hF.mono_α _ _ (min_le_min_right _ hij) (min_le_right _ _)).2 T.f_pos.le
  third₀ := fun i _ => (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hF.le _ (min_le_right i C.k)).2.2.2.1 T.f_pos.le) (by norm_num)).trans T.third₀
  third₁ := fun i _ => (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hF.le _ (min_le_right i C.k)).2.2.2.2 T.f_pos.le) (by norm_num)).trans T.third₁
  ρbar₀_eq := rfl
  ρbar₁_eq := rfl
  ρbar₂_eq := rfl
  coll₀ _ := rfl
  coll₁ _ := rfl
  coll₂ _ := rfl
  rootClass := ⟨∅, (T.roots_spec hF hα 𝓕 ℓr E).2.2.2⟩
  pairs_eq _ _ _ _ := rfl
  derivedOver_eq _ hj := StepFrame.torusOver_withSeq (T.seqAgree s hα 𝓕 ℓr E) hj
  rate := S.κ_rate
  ϱ_nonneg j := Real.rpow_nonneg (hF.pos _ (min_le_right j C.k)).1.le _
  collected_le n hn := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (hF.collected (c :=
        (T.consts s hα op s₀).collection) (fun i hi => congrArg (fun j =>
        s.α₀ j / T.f) (min_eq_left hi))
      (fun i hi => congrArg (fun j => s.α₁ j / T.f) (min_eq_left hi)) (fun i hi => rfl) T.E₀c_ge n hn)
    have e : min (j + 1 : ℕ) C.k = j + 1 := min_eq_left (by omega)
    change (if (j + 1 : ℕ) + (T.consts s hα op s₀).collection.depth C
        (j + 1) = n + 1 then collectedConst C κ ((T.consts s hα op s₀).collection.depth C) (fun j =>
        s.ĝ (min j C.k) ^ κ₀) (j + 1) else 0) = _
    unfold collectedConst
    beta_reduce
    rw [e]

include hF in
theorem hasClass (hsize : 20 * C.M * C.L ^ C.k < C.size) :
    ((T.frame s hα 𝓕 ℓr op s₀ nb).withSeq E).HasClass :=
  S.hasClass.2 _ S.L_eq (pd_spec S).1 (pd S).setting.layer_ϱb.ge (by
    have h := S.block_le
    rwa [← S.A_eq.2.2.2.1, ← (pd_spec S).2.2.2.2.1] at h) (S.ᾱ_class.1.trans (min_le_left _ _))
    (S.ᾱ_class.2.trans (min_le_left _ _)) (T.classNums hF hα 𝓕 ℓr E hsize)

include hF in
/-- **The numbers of the pairs of a step.** -/
def pairNums (hk1 : 1 ≤ C.k) : StepPairNums ((T.frame s hα 𝓕 ℓr op s₀ nb).withSeq E) := by
  have hβ : (pd S).β = 1 / 4 := (pd_spec S).2.2.2.2.2.2.2
  have hf := T.f_pos
  have hfR := T.fR_pos
  have hq : ∀ {a : ℝ}, 0 < a → a / T.f ≤ T.fR / 4 * a := fun {a} ha => by
    rw [div_le_iff₀ hf]
    have h := mul_le_mul_of_nonneg_right T.f_fR ha.le
    linarith only [h]
  -- the factors of the larger set are at most `1`
  have key : ∀ (m l : ℕ) {a : ℝ}, 0 < a → layerFactorPlus (1 / 2) (1 / 8) m l * (a / T.f) < layerFactor (1 / 4) m l * (T.fR * a) := fun m l a ha => by
    have w0 : 0 < ((2 : ℝ)⁻¹) ^ (m - l) := by positivity
    have h1 : layerFactorPlus (1 / 2) (1 / 8) m l ≤ 1 := layerFactorPlus_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) m l
    calc layerFactorPlus (1 / 2) (1 / 8) m l * (a / T.f) ≤ 1 * (a / T.f) := mul_le_mul_of_nonneg_right h1 (div_pos ha hf).le
      _ ≤ T.fR / 4 * a := (one_mul _).trans_le (hq ha)
      _ = 1 / 4 * (T.fR * a) := by ring
      _ < _ := mul_lt_mul_of_pos_right (by unfold layerFactor; linarith only [w0]) (mul_pos hfR ha)
  have ht0 := T.regJ_pos hF
  have htle := T.regJ_le hF
  obtain ⟨hreg, hlay, hcr, hcl⟩ := T.roots_spec hF hα 𝓕 ℓr E
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := T.rep_le
  have hL0 : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hbox : C.L * (21 * S.R₀.L * C.L ^ S.mB) ≤ C.L ^ C.eM := by have h := S.box_lt; rw [← S.L_eq] at h ⊢; exact h.le
  have hMc : 2 * (27 + C.L) * C.L ^ (pd S).setting.pair.mc ≤ C.L ^ C.eM := by have h := S.block_le; rwa [← S.A_eq.2.2.2.1, ← (pd_spec S).2.2.2.2.1] at h
  exact
    { layerPairs_eq := fun _ _ _ _ _ => rfl
      radii₀ := fun n hn l hl => by
        show layerFactorPlus (1 / 2) (1 / 8) (n + 1) l * (s.α₀ (min l C.k) / T.f) < layerFactor (pd S).β (n + 1) l * (T.fR * s.α₀ l)
        rw [hβ, min_eq_left (hl.trans hn)]; exact key _ _ (hF.pos l (hl.trans hn)).2.2.2.2.1
      radii₁ := fun n hn l hl => by
        show layerFactorPlus (1 / 2) (1 / 8) (n + 1) l * (s.α₁ (min l C.k) / T.f) < layerFactor (pd S).β (n + 1) l * (T.fR * s.α₁ l)
        rw [hβ, min_eq_left (hl.trans hn)]; exact key _ _ (hF.pos l (hl.trans hn)).2.2.2.2.2
      gauge₀ := fun l hl => by
        show 1 * (s.α₀ (min l C.k) / T.f) ≤ T.fR * s.α₀ l
        rw [min_eq_left hl, one_mul]
        have h0 := (hF.pos l hl).2.2.2.2.1
        exact (hq h0).trans (mul_le_mul_of_nonneg_right (div_le_self hfR.le (by norm_num)) h0.le)
      ρ₂_pos := fun n hn => mul_pos T.cρ_pos (div_pos (hF.pos _ (min_le_right n C.k)).2.2.2.2.1 hf)
      θmv_nonneg := fun m => mul_nonneg T.cmv_pos.le (hF.pos _ (min_le_right m C.k)).2.2.2.2.1.le
      roots_regular := hlay
      Kreg_le := fun l => (T.Kreg_mul_reg s l).le
      criticalFields_regular := hcr
      τr_le := fun l _ => T.regJ_CJ_le hF l
      roots_rep := fun rt hrt j Ω X hj hjk hb hint => by
        have hU : ∀ μ x, rt.P.U μ x ∈ G.carrier := fun μ x => by
          have h := (hcl.real_mem rt hrt μ x).1
          obtain ⟨-, e, -⟩ := exists_of_mem_stepRoots _ hrt
          rw [e] at h
          exact h
        exact S.reps.2.2.2.2 E.toSeqDom ((T.frame s hα 𝓕 ℓr op s₀ nb).withSeq E).Q₀ S.L_eq
            (pd_spec S).1 (pd S).setting.layer_ϱb.ge hMc S.mB_le hbox hjk (ht0 j)
          ((mul_le_mul_of_nonneg_left (htle j) (by positivity)).trans n1) ((mul_le_mul_of_nonneg_left (add_le_add (htle j) (htle j)) (by positivity)).trans n2)
          ((mul_le_mul_of_nonneg_left (htle j) (Real.sqrt_nonneg _)).trans n3) ((htle j).trans n4) ((mul_le_mul_of_nonneg_left (add_le_add (htle j) (htle j)) S.reps.2.2.1.le).trans n5)
          ((htle j).trans (n6.trans (min_le_left _ _))) ((htle j).trans (n6.trans (min_le_right _ _))) (S.ᾱ_class.1.trans (min_le_right _ _)) (S.ᾱ_class.2.trans (min_le_right _ _)) hU
          (hreg rt hrt hj hb hint)
      explicit_rep := fun {s'} {r tw P R F} hj hjk hN hint hE hF' => by
        have hρ₀ : 0 < s.α₀ (min P.j C.k) / T.f := div_pos (hF.pos _ (min_le_right P.j C.k)).2.2.2.2.1 hf
        have hρ₁ : 0 < s.α₁ (min P.j C.k) / T.f := div_pos (hF.pos _ (min_le_right P.j C.k)).2.2.2.2.2 hf
        have b₀ : s.α₀ (min P.j C.k) / T.f ≤ T.τ / T.f := div_le_div_of_nonneg_right (hF.le _ (min_le_right P.j C.k)).2.2.2.1 hf.le
        have b₁ : s.α₁ (min P.j C.k) / T.f ≤ T.τ / T.f := div_le_div_of_nonneg_right (hF.le _ (min_le_right P.j C.k)).2.2.2.2 hf.le
        have bτ : T.τ / T.f ≤ T.τ := div_le_self T.τ_pos.le T.one_le_f
        have bα : T.τ / T.f ≤ min S.ᾱ₀ S.ᾱ₁ := by
          have h := hq T.τ_pos
          have h' := mul_pos hfR T.τ_pos
          linarith only [h, h', T.fR_small]
        have hd : (T.rad s).factor s' P.j P.j ≤ 1 := by
          have h1 : (T.rad s).θ ≤ 1 := hF.valid.lt_one.le
          have h2 : 0 ≤ (T.rad s).θ := by linarith only [hF.valid.half_le]
          cases s' with
          | strict => exact mul_le_one₀ h1 (layerFactor_nonneg (hF.valid.β_le.trans (by norm_num)) _ _) (layerFactor_le_one hF.valid.β_nonneg _ _)
          | large => exact layerFactorPlus_le_one h2 h1 hF.valid.β_nonneg (hF.valid.β_le.trans (by norm_num)) _ _
        have hs : s.α₁ (min P.j C.k) / T.f ≤ 1 / 512 := by
          have h1 : (C.L : ℝ) ^ 2 * (s.α₀ (min P.j C.k) / T.f + s.α₁ (min P.j C.k) / T.f) ≤ 1 / (512 * Real.sqrt N) := hF.valid.small P.j
          have h2 : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
          have h3 := le_mul_of_one_le_left (add_pos hρ₀ hρ₁).le h2
          have h4 : 1 / (512 * Real.sqrt (N : ℝ)) ≤ 1 / 512 := one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le : (1 : ℝ) ≤ N)])
          linarith only [h1, h3, h4, hρ₀]
        have hc : s.α₀ (min P.j C.k) / T.f / T.CJ ≤ s.α₀ (min P.j C.k) / T.f := div_le_self hρ₀.le T.one_le_CJ
        have ha := add_le_add (htle P.j) (b₁.trans bτ)
        exact S.explicitReps.2.2.2.2 E.toSeqDom ((T.frame s hα 𝓕 ℓr op s₀ nb).withSeq E).Q₀ S.L_eq (pd_spec S).1 (pd S).setting.layer_ϱb.ge hMc S.mB_le hbox hjk hN hint hE hd
          (div_pos hρ₀ (zero_lt_one.trans_le T.one_le_CJ)).le (ht0 P.j) hρ₁ ((mul_le_mul_of_nonneg_left (htle P.j) (by positivity)).trans n1)
          ((mul_le_mul_of_nonneg_left ha (by positivity)).trans T.explicitRep_le.1) ((mul_le_mul_of_nonneg_left (htle P.j) (Real.sqrt_nonneg _)).trans n3) hs
          ((mul_le_mul_of_nonneg_left ha S.explicitReps.2.2.1.le).trans T.explicitRep_le.2) (hc.trans (b₀.trans (bα.trans (min_le_left _ _)))) (b₁.trans (bα.trans (min_le_right _ _)))
          (S.ᾱ_class.1.trans (min_le_right _ _)) (S.ᾱ_class.2.trans (min_le_right _ _)) (hF'.hasMargin hreg hj hint)
      gauges := fun {n} ℓ {j} hj hjk A {Ω U} hΩ hU hR => S.margin.2.2 ℓ E S.L_eq S.mB_le hbox hk1 hj hjk A hΩ hU hR (fun l _ => (ht0 l).le) (fun l _ => (mul_le_mul_of_nonneg_left (htle _) (by positivity)).trans n7)
        fun l hl => by
          have hlk := hl.trans hjk
          have h1 : s.α₀ (min (l - 1) C.k) / T.f ≤ s.α₀ (min l C.k) / T.f := div_le_div_of_nonneg_right (hF.mono_α _ _ (min_le_min_right _ (Nat.sub_le _ _)) (min_le_right _ _)).1 hf.le
          have h3 : S.Cgau * T.regJ s (l - 1) ≤ 1 / 2 * (s.α₀ (min l C.k) / T.f) := by
            have h2 := mul_le_mul_of_nonneg_right T.cr_gau (div_pos (hF.pos _ (min_le_right (l - 1) C.k)).2.2.2.2.1 hf).le
            show S.Cgau * (T.cr * (s.α₀ (min (l - 1) C.k) / T.f)) ≤ _
            linarith only [h1, h2]
          have h4 : 0 ≤ 1 / 2 * (s.α₀ (min l C.k) / T.f) := mul_nonneg (by norm_num) (div_nonneg (hF.pos _ (min_le_right l C.k)).2.2.2.2.1.le hf.le)
          exact h3.trans (le_mul_of_one_le_left h4 (pd S).setting.pair.one_le_Br)
      rotation_mem := fun i _ _ => (hF.turn i).1
      field_mem := fun i _ _ => (hF.turn i).2
      bP := T.bP
      κ_ge := S.κ_40
      B₀_ge := fun n hn => by
        refine le_trans ?_ T.B₀_ge
        have h1 := hF.Ec_le (n + 1) hn
        have h2 := hF.ϱ_le (n + 1) hn
        have h3 : 0 ≤ 2 ^ 9 * ((C.L : ℝ) ^ C.eM) ^ 4 := by positivity
        show T.bP + 2 ^ 9 * ((C.L : ℝ) ^ C.eM) ^ 4 * (S.E₀ + T.E₀c * s.ĝ (n + 1) ^ (κ₀ - 4) / 2) + s.ĝ (min (n + 1) C.k) ^ κ₀ / 2 + T.E₀c * s.ĝ (n + 1) ^ (κ₀ - 4) / 2 ≤ _
        rw [min_eq_left (Nat.succ_le_of_lt hn)]
        have h4 := mul_le_mul_of_nonneg_left (show S.E₀ + T.E₀c * s.ĝ (n + 1) ^ (κ₀ - 4) / 2 ≤ S.E₀ + 1 / 2 by linarith only [h1]) h3
        linarith only [h1, h2, h4] }

include hF in
/-- **The number of the scales which have not been collected.** -/
theorem depth_le {n : ℕ} (hn : n < C.k) : ∃ Ns : ℕ, 1 ≤ Ns ∧ (Ns : ℝ) ≤ T.created.a + T.created.b *
    logInv (s.ĝ n) ∧ ∀ j ≤ n, 1 ≤ j → n < j + (T.consts s hα op s₀).collection.depth C
    j → n < j + Ns := by
  have hK := T.one_le_KD
  have hK2 : 1 ≤ 2 * T.KD ^ 2 := by have h := one_le_pow₀ hK (n := 2); linarith only [h]
  have hg := (hF.pos n hn.le).1
  have hℓ := hF.γ_half n hn.le
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.log (2 * T.KD ^ 2) + logInv (s.ĝ n) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by have h := Real.log_nonneg hK2; linarith only [hB, h, hℓ]
  refine ⟨⌊B⌋₊ + 1, Nat.succ_pos _, ?_, fun j hj hj1 hd => ?_⟩
  · have h1 := Nat.floor_le hB0
    show ((⌊B⌋₊ + 1 : ℕ) : ℝ) ≤ 2 + Real.log (2 * T.KD ^ 2) + 1 * logInv (s.ĝ n)
    push_cast
    linarith only [h1, hB]
  · have hjk := hj.trans hn.le
    have h1 := hF.depth j n hj hn.le (R := (T.consts s hα op s₀).collection) (congrArg (fun i =>
        s.α₀ i / T.f) (min_eq_left hjk)) (congrArg (fun i =>
        s.α₁ i / T.f) (min_eq_left hjk)) rfl (by omega)
    have h2 : (T.consts s hα op s₀).collection.depthConstant D C T.f T.cρ = T.KD := rfl
    have hl : 0 ≤ Real.log (2 * T.KD ^ 2 * (s.ĝ n)⁻¹ ^ 2) := by
      rw [Real.log_mul (by positivity) (by positivity)]
      exact hB0.trans_eq hB
    have h3 : ((n - j : ℕ) : ℝ) ≤ B := by
      rw [h2] at h1
      refine (h1.trans (div_le_self hl (one_le_log_L C))).trans_eq ?_
      rw [Real.log_mul (by positivity) (by positivity), hB]; rfl
    have h4 := Nat.le_floor h3
    omega

include hF in
/-- **The numbers of the new `𝐑`-terms.** -/
def newRNums (_hs : s.IsAdmissible { D with γ := γ, γ_pos := hγ } C) : StepRNumbers
    ((T.frame s hα 𝓕 ℓr op s₀ nb).withSeq E) S.conn S.R₀ S.P₀ S.good S.𝔫 S.F
    (2 * S.E₀) S.cloc S.r₀R S.c₅ S.cdl S.Crm S.mB (21 * S.R₀.L) (T.regJ s) := by
  have hL := S.L_eq
  have hL1 : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hmw : S.𝔫.mw ≤ C.eM := by
    have h1 : C.L ^ S.𝔫.mw ≤ C.L ^ C.eM := (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) C.L_pos)).trans S.RWM
    exact (Nat.pow_le_pow_iff_right (by have := S.h28; have := S.L_eq; omega)).1 h1
  exact
    { h28 := S.h28, rM_pos := S.rM_pos, γ_pos := S.γF_pos, RW_ge := S.RW_ge, RW_le := S.RW_le, RX_ge := S.RX_ge, RW_ne := S.RW_ne, e_eq := S.F_e, β_eq := (pd_spec S).2.1.trans S.F_β, ccube_le := S.ccube_le
      cGam_le := S.cGam_F, one_le_mw := (by norm_num : 1 ≤ 3).trans S.mw_ge, RWM := S.RWM
      omega_le := le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by norm_num))
          (Real.exp_pos _).le) (pow_layerOmega_le S.F 12 rfl rfl le_rfl S.omega)
      walk_low := S.walk_low, walk_mw := S.walk_mw, walk_c := S.walk_c, sizes := ⟨0, 1, 1, 1, S.sizes⟩
      Bv := S.Bv, κp := S.κp, c₁₂ := S.c₁₂, C₁₉ := S.C₁₉, a₃ := S.a₃, a₅ := S.a₅, C₁₇ := S.C₁₇, C₁₉_nonneg := S.C₁₉_pos.le, objs := S.objs, source_c := S.source_c
      K := T.created, hasNums := hF.created, F_eq := rfl, L_eq := rfl, mM_eq := rfl, κ_eq := rfl, κp_eq := rfl, E₀_eq := rfl, ᾱ₀_eq := rfl, ᾱ₁_eq := rfl, cA_eq := rfl, CA_eq := rfl, C₁₀_eq := rfl, q_eq := rfl
      csp_eq := rfl, cG_eq := rfl, γF_eq := rfl, C₁₈_eq := rfl, fR_eq := rfl, Br_eq := (pd_spec S).2.2.2.2.2.2.1.symm, C₁₉_eq := rfl, c₁₂_eq := rfl, CB_eq := rfl, rs_eq := rfl, r₀_le := le_rfl
      α₀_eq := fun _ _ => rfl, α₁_eq := fun _ _ => rfl, ϱ_eq := fun j hj _ => congrArg (fun i => s.ĝ i ^ κ₀) (min_eq_left hj)
      depth_le := fun n hn => T.depth_le hF hα hn
      r_dvd := fun n hk j hj _ => CubeSystem.r_side_dvd_r_of_le (hj.trans (Nat.le_succ n)) hk
      ρ₀_pos := fun i => div_pos (hF.pos _ (min_le_right i C.k)).2.2.2.2.1 T.f_pos, c_pos := T.cρ_pos, c_le := T.cρ_le
      weights_le := fun j hj => by
        show 2 ^ 31 * Real.sqrt N * (C.L : ℝ) ^ 3 * T.CJ / (T.cρ * min (s.α₀ (min j C.k) / T.f) (s.α₀ (min (j + 1) C.k) / T.f)) ≤ 2 ^ 31 * Real.sqrt N * (C.L : ℝ) ^ 3 * T.CJ / (T.cρ * (s.α₀ j / T.f))
        rw [min_eq_left hj.le, min_eq_left (Nat.succ_le_of_lt hj), min_eq_left (div_le_div_of_nonneg_right (hF.mono_α j (j + 1) (Nat.le_succ j) hj).1 T.f_pos.le)]
      space_sum := by have h := S.space_sum; rw [← (pd_spec S).2.2.2.2.2.2.1] at h; exact h
      space_five := S.space_five, rep_le₀ := S.rep_le₀, rep_le₁ := S.rep_le₁
      sets := fun n hn => hF.sets n hn rfl rfl }

end Roots

end ThresholdStage

end CoreLean.WilsonLoop

end
