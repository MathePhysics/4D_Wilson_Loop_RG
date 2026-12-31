module

public import CoreLean.WilsonLoop.Core.CentreOuterRadii
public import CoreLean.WilsonLoop.Core.EvaluationPairs
public import CoreLean.WilsonLoop.Core.ExplicitLayerBounds
public import CoreLean.WilsonLoop.Core.GluedFamilyPair
public import CoreLean.WilsonLoop.Core.TreatedCoupling
public import CoreLean.WilsonLoop.Core.ZoneCutoffGeometry

/-!
# Radii at the inner sites and on the transition

Core `prop:membership-chain`(b),(c), `eq:excess-room`. The estimate of the
logarithm itself in `ZoneRoom` has no factor from changing the unit. We keep
this restriction separate from the estimates that gain a power of the spacing.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom SequenceAverages

/-- The number of `eq:excess-room`, with `K = max C₂₉ C₃₂`. -/
def innerNu (ρ : StepRadii) (K : ℝ) :=
  layerMargin ρ.β ρ.θ / (6 * K * ρ.CJ * ρ.Cα)

/-- Reserve the room of `ExplicitConditions.of_isExcessOn_room` below the last
scale. At the last scale we allow a further contraction by `θ`. -/
def innerTarget (ρ : StepRadii) (n j i : ℕ) :=
  if j < n then ρ.θ * layerFactor ρ.β j i - ρ.θ * ρ.β / 8 * 2⁻¹ ^ (n - i)
  else ρ.θ * layerFactorPlus ρ.θ ρ.β j i

/-- The part of the room of `eq:layer-factor-plus` which is left for the transition between the two representations. -/
def zoneReserve (ρ : StepRadii) (n i : ℕ) : ℝ := ρ.room * 2⁻¹ ^ (n - i) / 4

/-- The factors of the joined pair: the factors `c⁺_{n,i}` at the last scale. Away from the old region the form of the argument has this size, up to the reserve. -/
def zoneTarget (ρ : StepRadii) (n j i : ℕ) : ℝ := if j < n then innerTarget ρ n j i else layerFactorPlus ρ.θ ρ.β j i

/-- The factors of the outer representation. -/
def zoneOutside (ρ : StepRadii) (n j i : ℕ) : ℝ := zoneTarget ρ n j i - zoneReserve ρ n i

/-- The bound of the transition in the layer `i`, which the reserve covers. -/
def zoneTwist (ρ : StepRadii) (n i : ℕ) : ℝ := zoneReserve ρ n i * ρ.ρ₁ i / 2048

/-- The real centre after paying for the second identity of `eq:third-inside`. -/
def innerFactor (ρ : StepRadii) (j : ℕ) (θb : ℝ) (i : ℕ) :=
  θb * layerFactor ρ.β j i + (ρ.θ - θb) * layerMargin ρ.β ρ.θ / 64

variable {C : CubeSystem} {N n j h w r t p : ℕ} {ρ : StepRadii} {θb K b q : ℝ}
  {W Y : Finset (Site C.size)} {Ω : ℕ → Finset (Site C.size)} {θ χ : Site C.size → ℝ}

/-- Numerical conclusions used by the two representations of `prop:third-pair`.
The bound `b` is `C (b₀ + ω)`. The number `q` bounds the outer form in the
unit of layer `h` and both factors of the transition, as well as `b`. -/
structure ThirdZoneNumbers (C : CubeSystem) (N n j h : ℕ) (ρ : StepRadii)
    (θb K b q R : ℝ) (p : ℕ) : Prop where
  small : ∀ i, ρ.ρ₁ i ∈ Set.Icc 0 (1 / 64) ∧ Real.sqrt N * ρ.ρ₀ i ≤ 1 / 512
  centre : ∀ i, 0 ≤ innerFactor ρ j θb i ∧
    innerFactor ρ j θb i + (ρ.θ - θb) * layerMargin ρ.β ρ.θ / 64 ≤ innerTarget ρ n j i
  target : ∀ i, innerTarget ρ n j i ∈ Set.Icc (3 / 16) 1
  margin : ∀ i, 2 * (1 + 8 * (p : ℝ)⁻¹) * (1 / 64) ≤ innerTarget ρ n j i
  outer : ZoneAllowance j ρ.ρ₀ ρ.ρ₁ (fun i ↦ ρ.ρ₁ i / 65536) (fun _ ↦ 1 / 128) (innerTarget ρ n j)
  overlap : ZoneAllowance j ρ.ρ₀ ρ.ρ₁ (fun i ↦ ρ.ρ₁ i / 65536) (fun _ ↦ 1 / 128) (fun _ ↦ 1 / 64)
  move : b ∈ Set.Icc 0 (1 / 4)
  twist : 0 ≤ q ∧ 2 * q ≤ 1 / 1024 ∧ 32 * q ≤ 1 / 1024 ∧ 32 * q / 2 < R
  transition : ∀ a b' d : ℝ, 0 ≤ a → a ≤ b → 0 ≤ b' → b' ≤ q → 0 ≤ d → d ≤ q →
    2 * a ≤ 2 * q ∧ d ≤ 1 ∧ (1 + 2 * a) * (1 + b') * (1 + 2 * d) - 1 ≤ 32 * q / 2
  inner : ∀ i l, i ≤ l → C.spacing i / C.spacing l * (b * oldLayerDecay C.L h l) ≤
      (ρ.θ - θb) * innerNu ρ K * ρ.ρ₀ i →
    let u := C.spacing i / C.spacing l * (2 * ((C.L : ℝ) ^ 16 * (b * oldLayerDecay C.L h l)))
    u ≤ 1 / 1024 ∧ 20 * ρ.CJ * ρ.Cα * u ≤ (innerTarget ρ n j i - innerFactor ρ j θb i) * ρ.ρ₀ i ∧
      20 * ρ.CJ * ρ.Cα * u ≤ (1 / 64 - 1 / 128) * ρ.ρ₀ i
  band : ∀ i, i ≤ h → q ≤ innerNu ρ K * ρ.ρ₀ i →
    let c := 512 * q + 2 * (p : ℝ)⁻¹ * (512 * q) + (p : ℝ)⁻¹ * (32 * q)
    32 * q ≤ ρ.ρ₁ i / 65536 ∧ C.spacing i * c ≤ C.spacing h * (ρ.ρ₁ i / 65536) ∧
      C.spacing i ^ 2 * c ≤ C.spacing h ^ 2 * (ρ.ρ₁ i / 65536)
  realCentre :
    64 * (10 * ρ.Cα + (1 + 512 * N) * ρ.CJ) * (C.L : ℝ) ^ 19 ≤ 6 * K * ρ.CJ * ρ.Cα →
    let m := (C.L : ℝ) ^ 19 * ((ρ.θ - θb) * innerNu ρ K)
    m ∈ Set.Icc 0 (1 / 2) ∧
    (∀ i, θb * layerFactor ρ.β j i + (10 * ρ.Cα + (1 + 512 * N) * ρ.CJ) * m ≤
      innerFactor ρ j θb i) ∧
    ∀ i l (a : ℝ), C.spacing i / C.spacing l * (a * oldLayerDecay C.L h l) ≤
        (ρ.θ - θb) * innerNu ρ K * ρ.ρ₀ i →
      C.spacing i / C.spacing l * ((C.L : ℝ) ^ 19 * a * oldLayerDecay C.L h l) ≤ m * ρ.ρ₀ i
  outerField : ∀ i (a : ℝ), C.spacing i / C.spacing h * a ≤ innerNu ρ K * ρ.ρ₀ i →
    C.spacing i / C.spacing h * (a + 10 * a) ≤ 1 / 128 * ρ.ρ₀ i ∧
      C.spacing i / C.spacing h * (a + 10 * a) ≤ 1 / 128 * ρ.ρ₁ i
  formCut : 192 * (C.L : ℝ) * ρ.Cα ≤
      (ρ.θ - θb) * (1 - ρ.β) * C.M * C.R (h + 1) →
    64 * (C.L : ℝ) * ρ.Cα / ((C.M : ℝ) * C.R (h + 1)) ≤
      (ρ.θ - θb) * (1 - ρ.β) / 3

/-- The extra room needed beyond the conclusion of `prop:membership-chain`.
For a lower scale it suffices to reserve a quarter of `θ β` between the two
radii. At the last scale the target here has an additional factor `θ`. -/
theorem innerGap (hv : ρ.IsValid N C.L) (hθ : θb ∈ Set.Icc 0 ρ.θ)
    (hl : j < n → ρ.θ * ρ.β / 4 ≤ ρ.θ - θb)
    (hu : ¬j < n → (ρ.θ - θb) / 32 ≤ ρ.θ ^ 2 - θb) (i : ℕ) :
    θb * layerFactor ρ.β j i + (ρ.θ - θb) * layerMargin ρ.β ρ.θ / 32 ≤ innerTarget ρ n j i := by
  have hδ := sub_nonneg.2 hθ.2
  have h₀ := hθ.1.trans hθ.2
  have hβ := hv.β_nonneg
  have h₁ : 3 / 4 ≤ layerFactor ρ.β j i :=
    le_trans (by linarith only [hv.β_le]) (one_sub_le_layerFactor hβ j i)
  have hk : layerMargin ρ.β ρ.θ ≤ 1 / 8 :=
    (min_le_left _ _).trans
      (by linarith only [(mul_le_of_le_one_right hβ hv.lt_one.le).trans hv.β_le])
  have hk' := mul_le_mul_of_nonneg_left hk hδ
  unfold innerTarget
  split
  · rename_i h
    have hp : (2⁻¹ : ℝ) ^ (n - i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left h₁ hδ, hk', hl h, hδ,
      mul_le_mul_of_nonneg_left hp (mul_nonneg h₀ hβ)]
  · rename_i h
    have hc := mul_layerFactor_le_layerFactorPlus hβ (hv.β_le.trans (by norm_num))
      h₀ hv.lt_one.le j i
    have h₂ := mul_le_mul (hu h) h₁ (by norm_num) (le_trans (by positivity) (hu h))
    linarith only [mul_le_mul_of_nonneg_left hc h₀, h₂, hδ, hk']

/-- Numbers for sites (b) and (c) of `prop:membership-chain`. The two bounds
on `K` absorb the cost of the backward neighbour and of the two derivatives.
The extra gap is the cost of the contraction in `innerTarget`. -/
theorem thirdZoneNumbers [NeZero N] (hv : ρ.IsValid N C.L)
    (hθ : θb ∈ Set.Icc 0 ρ.θ)
    (hgap : ∀ i, θb * layerFactor ρ.β j i +
      (ρ.θ - θb) * layerMargin ρ.β ρ.θ / 32 ≤ innerTarget ρ n j i)
    (hK : 2 ^ 27 ≤ K) (hL : 512 * (C.L : ℝ) ^ 16 ≤ K)
    {A b₀ ω R : ℝ} (hA : 0 ≤ A) (hb₀ : 0 ≤ b₀) (hω : 0 ≤ ω)
    (hb : A * (b₀ + ω) ≤ q) (hq : q ≤ 1 / 32768) (hR : 16 * q < R) (hp : 2 ≤ p) :
    ThirdZoneNumbers C N n j h ρ θb K (A * (b₀ + ω)) q R p := by
  have hθ₀ := hθ.1.trans hθ.2
  have hθ₁ := hv.lt_one.le
  have hβ := hv.β_nonneg
  have hβ₁ : ρ.β ≤ 1 := hv.β_le.trans (by norm_num)
  have hk := layerMargin_nonneg hβ hβ₁ hθ₀ hθ₁
  have hk' : layerMargin ρ.β ρ.θ ≤ 1 / 8 :=
    (min_le_left _ _).trans (by linarith only [(mul_le_of_le_one_right hβ hθ₁).trans hv.β_le])
  have hδ := sub_nonneg.2 hθ.2
  have hδk := mul_nonneg hδ hk
  have hδk' : (ρ.θ - θb) * layerMargin ρ.β ρ.θ ≤ 1 / 8 :=
    (mul_le_of_le_one_left hk ((sub_le_self _ hθ.1).trans hθ₁)).trans hk'
  have hn : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hsmall (i) : ρ.ρ₀ i + ρ.ρ₁ i ≤ 1 / (512 * Real.sqrt N) :=
    (le_mul_of_one_le_left (add_nonneg (hv.ρ₀_nonneg i) (hv.ρ₁_nonneg i))
      (one_le_pow₀ (Nat.one_le_cast.2 C.L_pos))).trans (hv.small i)
  have hs (i) : ρ.ρ₀ i + ρ.ρ₁ i ≤ 1 / 512 :=
    (hsmall i).trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [hn]))
  have hs₀ (i) := (le_add_of_nonneg_right (hv.ρ₁_nonneg i)).trans (hs i)
  have hs₁ (i) := (le_add_of_nonneg_left (hv.ρ₀_nonneg i)).trans (hs i)
  have ht (i) : innerTarget ρ n j i ∈ Set.Icc (3 / 16) 1 := by
    unfold innerTarget
    split
    · have hl : 3 / 4 ≤ layerFactor ρ.β j i :=
        le_trans (by linarith only [hv.β_le]) (one_sub_le_layerFactor hβ j i)
      have h₁ := mul_le_mul hv.half_le hl (by norm_num) hθ₀
      have h₂ := mul_le_of_le_one_right (by positivity : 0 ≤ ρ.θ * ρ.β / 8)
        (show (2⁻¹ : ℝ) ^ (n - i) ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num))
      constructor
      · linarith only [h₁, h₂, (mul_le_of_le_one_left hβ hθ₁).trans hv.β_le]
      · exact (sub_le_self _ (by positivity)).trans
          ((mul_le_of_le_one_right hθ₀ (layerFactor_le_one hβ j i)).trans hθ₁)
    · have hl : 3 / 8 ≤ layerFactorPlus ρ.θ ρ.β j i :=
        le_trans (by linarith only [hv.β_le])
          (half_mul_one_sub_le_layerFactorPlus hβ hβ₁ hv.half_le hθ₁ j i)
      exact ⟨le_trans (by norm_num) (mul_le_mul hv.half_le hl (by norm_num) hθ₀),
        (mul_le_of_le_one_right hθ₀ (layerFactorPlus_le_one hθ₀ hθ₁ hβ hβ₁ j i)).trans hθ₁⟩
  have hall (d : ℕ → ℝ) (hd : ∀ i, 1 / 64 ≤ d i) :
      ZoneAllowance j ρ.ρ₀ ρ.ρ₁ (fun i ↦ ρ.ρ₁ i / 65536) (fun _ ↦ 1 / 128) d := by
    refine ⟨fun i ↦ by constructor <;> norm_num, ?_, ?_⟩
    · intro i _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [hs₁ i, hd i]) (hv.ρ₀_nonneg i)
    · intro i _
      linarith only [mul_le_mul_of_nonneg_right (hd i) (hv.ρ₁_nonneg i)]
  have hp' : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)
  have hb' := mul_nonneg hA (add_nonneg hb₀ hω)
  have hq' := hb'.trans hb
  have hK' : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have hJ := one_pos.trans_le hv.one_le_CJ
  have hα := one_pos.trans_le hv.one_le_Cα
  have hν : 0 ≤ innerNu ρ K := div_nonneg hk (by positivity)
  have hνeq : 6 * K * ρ.CJ * ρ.Cα * innerNu ρ K = layerMargin ρ.β ρ.θ :=
    mul_div_cancel₀ _ (by positivity)
  refine ⟨?_, ?_, ht, fun i ↦ le_trans (by linarith only [hp']) (ht i).1,
    hall _ (fun i ↦ le_trans (by norm_num) (ht i).1), hall _ (fun _ ↦ le_rfl),
    ⟨hb', (hb.trans hq).trans (by norm_num)⟩,
    ⟨hq', by linarith only [hq], by linarith only [hq], by linarith only [hR]⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨⟨hv.ρ₁_nonneg i, (hs₁ i).trans (by norm_num)⟩, ?_⟩
    have hs' := (le_add_of_nonneg_right (hv.ρ₁_nonneg i)).trans (hsmall i)
    linarith only [(le_div_iff₀ (mul_pos (by norm_num) (one_pos.trans_le hn))).1 hs']
  · intro i
    unfold innerFactor
    exact ⟨add_nonneg (mul_nonneg hθ.1 (layerFactor_nonneg hβ₁ j i)) (by positivity),
      by linarith only [hgap i]⟩
  · intro a b' d ha ha' hb₁ hb₂ hd hd'
    have hx := ha'.trans hb
    refine ⟨by linarith only [hx], by linarith only [hd', hq], ?_⟩
    have ht' : (1 + 2 * a) * (1 + b') * (1 + 2 * d) ≤
        (1 + 2 * q) * (1 + q) * (1 + 2 * q) := by gcongr
    have h₂ := mul_le_mul_of_nonneg_right (show q ≤ 1 / 2 by linarith only [hq]) hq'
    have h₃ := mul_le_mul_of_nonneg_right h₂ hq'
    linarith only [ht', h₂, h₃, hq']
  · intro i l _ hl u
    have hi := hv.ρ₀_nonneg i
    have hx := div_pos (C.spacing_pos i) (C.spacing_pos l)
    have hy := oldLayerDecay_nonneg C.L h l
    have hu : 0 ≤ u := by unfold u; positivity
    have hu' : 20 * ρ.CJ * ρ.Cα * u ≤
        (ρ.θ - θb) * layerMargin ρ.β ρ.θ / 64 * ρ.ρ₀ i := by
      have h₁ := mul_le_mul_of_nonneg_left hl
        (by positivity : 0 ≤ 40 * ρ.CJ * ρ.Cα * (C.L : ℝ) ^ 16)
      have h₂ := mul_le_mul_of_nonneg_right hL
        (by positivity : 0 ≤ ρ.CJ * ρ.Cα * ((ρ.θ - θb) * innerNu ρ K * ρ.ρ₀ i))
      have h₃ := congrArg (fun z ↦ (ρ.θ - θb) * z * ρ.ρ₀ i) hνeq
      unfold u
      linarith only [h₁, h₂, h₃, mul_nonneg hδk hi]
    have h₁ := mul_le_mul_of_nonneg_right hδk' hi
    have h₂ := mul_le_mul_of_nonneg_right
      (one_le_mul_of_one_le_of_one_le hv.one_le_CJ hv.one_le_Cα) hu
    refine ⟨by linarith only [hu', h₁, h₂, hs₀ i], hu'.trans ?_, by linarith only [hu', h₁, hi]⟩
    apply mul_le_mul_of_nonneg_right _ hi
    unfold innerFactor
    linarith only [hgap i]
  · intro i hi hqi c
    have h₁ := mul_le_mul_of_nonneg_right hK (mul_nonneg hα.le hν)
    have h₂ := mul_le_mul_of_nonneg_right hv.one_le_CJ (by positivity : 0 ≤ K * ρ.Cα * innerNu ρ K)
    have h₃ : 134217728 * (innerNu ρ K * ρ.Cα) ≤ 1 := by
      linarith only [h₁, h₂, hνeq, hk']
    have h₄ := mul_le_mul_of_nonneg_left (hv.ρ₀_le i) hν
    have h₅ := mul_le_mul_of_nonneg_right h₃ (hv.ρ₁_nonneg i)
    have h₆ := mul_le_mul_of_nonneg_right hp' hq'
    have hc : c ≤ ρ.ρ₁ i / 65536 := by
      unfold c
      linarith only [hqi, h₄, h₅, h₆, hq']
    have hsc := C.spacing_monotone hi
    have hc₀ : 0 ≤ c := by unfold c; positivity
    exact ⟨by linarith only [hqi, h₄, h₅, hq'], mul_le_mul hsc hc hc₀ (C.spacing_pos h).le,
      mul_le_mul (pow_le_pow_left₀ (C.spacing_pos i).le hsc 2) hc hc₀ (sq_nonneg _)⟩
  · intro hcost m
    have hm : 0 ≤ m := by unfold m; positivity
    have h₁ := mul_le_mul_of_nonneg_right hcost (mul_nonneg hδ hν)
    have h₂ := congrArg (fun z ↦ (ρ.θ - θb) * z) hνeq
    have h₃ : (10 * ρ.Cα + (1 + 512 * N) * ρ.CJ) * m ≤
        (ρ.θ - θb) * layerMargin ρ.β ρ.θ / 64 := by
      unfold m
      linarith only [h₁, h₂]
    have h₄ := mul_le_mul_of_nonneg_right hv.one_le_Cα hm
    have h₅ : 0 ≤ (1 + 512 * N) * ρ.CJ * m := by positivity
    refine ⟨⟨hm, by linarith only [h₃, h₄, h₅, hδk']⟩,
      fun _ ↦ add_le_add le_rfl h₃, ?_⟩
    intro i l a hl
    have ht := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (C.L : ℝ) ^ 19)
    unfold m
    linarith only [ht]
  · intro i a ha
    have h₁ := mul_le_mul_of_nonneg_right hK (mul_nonneg hα.le hν)
    have h₂ := mul_le_mul_of_nonneg_right hv.one_le_CJ (by positivity : 0 ≤ K * ρ.Cα * innerNu ρ K)
    have h₃ : 1408 * (innerNu ρ K * ρ.Cα) ≤ 1 := by
      linarith only [h₁, h₂, hνeq, hk', mul_nonneg hν hα.le]
    have h₄ : 1408 * innerNu ρ K ≤ 1 := by
      linarith only [h₃, mul_le_mul_of_nonneg_left hv.one_le_Cα hν]
    constructor
    · linarith only [ha, mul_le_mul_of_nonneg_right h₄ (hv.ρ₀_nonneg i)]
    · linarith only [ha, mul_le_mul_of_nonneg_right h₃ (hv.ρ₁_nonneg i),
        mul_le_mul_of_nonneg_left (hv.ρ₀_le i) hν]
  · intro hc
    have hM : 0 < C.M := pow_pos C.L_pos _
    have hRh : 0 < C.R (h + 1) := pow_pos C.L_pos _
    rw [div_le_iff₀ (by positivity)]
    linarith only [hc]

theorem zoneReserve_mem (hv : ρ.IsValid N C.L) (i : ℕ) : zoneReserve ρ n i ∈ Set.Icc 0 (1 / 32) := by
  have h₁ : ρ.room ≤ 1 / 8 := (min_le_left _ _).trans (by linarith only [mul_le_of_le_one_right hv.β_nonneg hv.lt_one.le, hv.β_le])
  have h₂ : ρ.room * 2⁻¹ ^ (n - i) ≤ ρ.room := mul_le_of_le_one_right hv.room_nonneg (pow_le_one₀ (by norm_num) (by norm_num))
  have h₃ : 0 ≤ ρ.room * 2⁻¹ ^ (n - i) := mul_nonneg hv.room_nonneg (by positivity)
  unfold zoneReserve
  exact ⟨by linarith only [h₃], by linarith only [h₁, h₂]⟩

theorem innerTarget_le_zoneTarget (hv : ρ.IsValid N C.L) (i : ℕ) : innerTarget ρ n j i ≤ zoneTarget ρ n j i := by
  unfold zoneTarget
  split
  · exact le_rfl
  · rename_i h
    unfold innerTarget
    rw [ite_eq_right h]
    exact mul_le_of_le_one_left (layerFactorPlus_nonneg (by linarith only [hv.half_le]) hv.lt_one.le hv.β_nonneg (by linarith only [hv.β_le]) j i) hv.lt_one.le

theorem zoneTarget_le_one {s : ℝ} (hv : ρ.IsValid N C.L) (H : ThirdZoneNumbers C N n j h ρ θb K b q s p) (i : ℕ) : zoneTarget ρ n j i ≤ 1 := by
  unfold zoneTarget
  split
  · exact (H.target i).2
  · exact layerFactorPlus_le_one (by linarith only [hv.half_le]) hv.lt_one.le hv.β_nonneg (by linarith only [hv.β_le]) j i

/-- The transition is covered by the reserve, outside and on the overlap. -/
theorem zoneTwistAllowance {s : ℝ} (hv : ρ.IsValid N C.L) (H : ThirdZoneNumbers C N n j h ρ θb K b q s p) :
    (∀ i, zoneTwist ρ n i ∈ Set.Icc 0 (1 / 2048)) ∧ ZoneAllowance j ρ.ρ₀ ρ.ρ₁ (zoneTwist ρ n) (zoneOutside ρ n j) (zoneTarget ρ n j) ∧
      ZoneAllowance j ρ.ρ₀ ρ.ρ₁ (zoneTwist ρ n) (fun _ ↦ 1 / 128) (fun _ ↦ 1 / 64) := by
  have h₀ (i) := zoneReserve_mem (n := n) hv i
  have h₁ (i) : 3 / 16 ≤ zoneTarget ρ n j i := (H.target i).1.trans (innerTarget_le_zoneTarget hv i)
  have h₂ (i) := zoneTarget_le_one hv H i
  have h₃ (i) : 0 ≤ zoneReserve ρ n i * ρ.ρ₁ i := mul_nonneg (h₀ i).1 (hv.ρ₁_nonneg i)
  have h₄ (i) : zoneReserve ρ n i * ρ.ρ₁ i ≤ 1 / 32 * ρ.ρ₁ i := mul_le_mul_of_nonneg_right (h₀ i).2 (hv.ρ₁_nonneg i)
  have h₅ (i) : zoneReserve ρ n i * ρ.ρ₁ i ≤ zoneReserve ρ n i := mul_le_of_le_one_right (h₀ i).1 (by linarith only [(H.small i).1.2])
  have h₆ (i) : zoneOutside ρ n j i ∈ Set.Icc 0 1 := by
    unfold zoneOutside
    exact ⟨by linarith only [h₁ i, (h₀ i).2], by linarith only [h₂ i, (h₀ i).1]⟩
  have h₇ (i) : 0 ≤ zoneTwist ρ n i := div_nonneg (h₃ i) (by norm_num)
  have h₈ (i) : 2 ^ 9 * zoneTwist ρ n i = zoneReserve ρ n i * ρ.ρ₁ i / 4 := by unfold zoneTwist; ring
  refine ⟨fun i ↦ ⟨h₇ i, ?_⟩, ⟨h₆, fun i _ ↦ ?_, fun i _ ↦ ?_⟩, H.overlap.factor, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · unfold zoneTwist
    linarith only [h₅ i, (h₀ i).2]
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hv.ρ₀_nonneg i)
    have h₉ : 2 ^ 9 * zoneTwist ρ n i * zoneOutside ρ n j i ≤ 2 ^ 9 * zoneTwist ρ n i := mul_le_of_le_one_right (mul_nonneg (by norm_num) (h₇ i)) (h₆ i).2
    have e : zoneTarget ρ n j i = zoneOutside ρ n j i + zoneReserve ρ n i := by unfold zoneOutside; ring
    rw [add_mul, one_mul, e]
    linarith only [h₉, h₈ i, h₅ i, (h₀ i).1]
  · have e : zoneTarget ρ n j i * ρ.ρ₁ i = zoneOutside ρ n j i * ρ.ρ₁ i + zoneReserve ρ n i * ρ.ρ₁ i := by unfold zoneOutside; ring
    rw [e, h₈ i]
    linarith only [h₃ i]
  · refine (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by norm_num) (hv.ρ₀_nonneg i))).trans (H.overlap.plaq i hi)
    have h₉ : zoneTwist ρ n i ≤ ρ.ρ₁ i / 65536 := by unfold zoneTwist; linarith only [h₄ i]
    linarith only [h₉]
  · rw [h₈ i]
    linarith only [h₄ i, hv.ρ₁_nonneg i]

/-- The sizes of the transition in the layers which meet it. -/
theorem zoneTwistBand {i : ℕ} (hi : i ≤ h) (hq : 0 ≤ q) (hb : 2 ^ 22 * q ≤ zoneReserve ρ n i * ρ.ρ₁ i) :
    let c := 512 * q + 2 * (p : ℝ)⁻¹ * (512 * q) + (p : ℝ)⁻¹ * (32 * q)
    32 * q ≤ zoneTwist ρ n i ∧ C.spacing i * c ≤ C.spacing h * zoneTwist ρ n i ∧ C.spacing i ^ 2 * c ≤ C.spacing h ^ 2 * zoneTwist ρ n i := by
  intro c
  have h₁ : 2 ^ 11 * q ≤ zoneTwist ρ n i := by unfold zoneTwist; linarith only [hb]
  have hp : (p : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one p
  have h₂ : (p : ℝ)⁻¹ * q ≤ q := mul_le_of_le_one_left hq hp
  have h₃ : c ≤ zoneTwist ρ n i := by
    have e : c = 512 * q + 1056 * ((p : ℝ)⁻¹ * q) := by unfold c; ring
    rw [e]
    linarith only [h₁, h₂, hq]
  have h₄ : 0 ≤ c := by unfold c; positivity
  have h₅ : C.spacing i ≤ C.spacing h := C.spacing_monotone hi
  have h₆ : 0 ≤ C.spacing i := (C.spacing_pos i).le
  exact ⟨by linarith only [h₁, hq], mul_le_mul h₅ h₃ h₄ (h₆.trans h₅), mul_le_mul (pow_le_pow_left₀ h₆ h₅ 2) h₃ h₄ (by positivity)⟩

/-- The instance of the cut-offs of `exists_zoneBand` for the radii of
`prop:membership-chain`. Take `r = 5 M_c L^h` and `w = M_c`. The second
clause of `hband` is in the unit of the gauge itself. -/
def ZoneBand.thirdZoneSetup {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq C.toScales C.eM he R) {G : GaugeGroup N}
    (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified) (U : Config N C.size)
    {s β : ℝ} (hchart : ZoneLogChart G s)
    (hv : ρ.IsValid N C.L) (H : ThirdZoneNumbers C N n j h ρ θb K b q s p)
    (B : ZoneBand C h w r t p W θ χ)
    (hΩ : Ω 0 = Finset.univ) (ha : ∀ i < j, Ω (i + 1) ⊆ Ω i)
    (hj : j ≤ C.k) (hN : 8 < SequenceAverages.N0 D.toSeqDom) (hβ : β ∈ Set.Icc 0 1)
    {X : Finset (Site C.size)} (hY : siteNbhd X (C.L ^ h + 2) ⊆ Y)
    (hfar : ∀ x ∈ X, ∀ i ≤ j, x ∈ layerOf Ω j X i → h < i →
      (∀ y, dinf y x ≤ C.L ^ i + 2 → y ∈ siteNbhd W (r + 4 * C.L ^ h)) ∨
      (∀ y, dinf y x ≤ C.L ^ i + 2 → y ∉ siteNbhd W t))
    (hband : ∀ i ≤ j, ∀ x ∈ layerOf Ω j Finset.univ i,
      ∀ y ∈ (Y \ siteNbhd W r) ∩ siteNbhd W (r + w * C.L ^ h), dinf x y ≤ C.L ^ i →
      i ≤ h ∧ 2 ^ 22 * q ≤ zoneReserve ρ n i * ρ.ρ₁ i) : ZoneSetup D G where
  lie := hG
  complex := hGc
  U := U
  Ω := Ω
  j := j
  h := h
  X := X
  O := Y \ siteNbhd W r
  I := Y ∩ siteNbhd W t
  E := (Y \ siteNbhd W r) ∩ siteNbhd W (r + w * C.L ^ h)
  Z := (Y ∩ siteNbhd W t) ∩ (Y \ siteNbhd W r)
  χ := χ
  θ := θ
  β := β
  CJ := ρ.CJ
  ρ₀ := ρ.ρ₀
  ρ₁ := ρ.ρ₁
  d := zoneTarget ρ n j
  dZ := fun _ ↦ 1 / 64
  dO := zoneOutside ρ n j
  dOZ := fun _ ↦ 1 / 128
  m := zoneTwist ρ n
  c₀ := 32 * q
  c := 512 * q
  κ := (p : ℝ)⁻¹
  k := (p : ℝ)⁻¹
  r := s
  chart := hchart
  zero := hΩ
  anti := ha
  scale := hj
  size := hN
  exponent := hβ
  pos := one_pos.trans_le hv.one_le_CJ
  rad := hv.ρ₀_nonneg
  small i := (H.small i).1
  deriv := mul_nonneg (by norm_num) H.twist.1
  twist := (zoneTwistAllowance hv H).1
  outer := (zoneTwistAllowance hv H).2.1
  overlap := (zoneTwistAllowance hv H).2.2
  factors i _ := ⟨le_trans (by norm_num) ((H.target i).1.trans (innerTarget_le_zoneTarget hv i)), by norm_num⟩
  unique i _ := by linarith only [(H.small i).1.2]
  margin i _ := (H.margin i).trans (innerTarget_le_zoneTarget hv i)
  gaugeCut := B.outer.toIsUnitCutoff
  formCut := B.inner.toIsUnitCutoff
  room := B.zoneRoom fun i hi x hx y hy hd ↦
    zoneTwistBand (hband i hi x hx y hy hd).1 H.twist.1 (hband i hi x hx y hy hd).2
  common := (B.zoneCover hY hfar).1
  left := Finset.inter_subset_left
  right := Finset.inter_subset_right
  nearI := (B.zoneCover hY hfar).2.1
  nearO := (B.zoneCover hY hfar).2.2.1
  cover := (B.zoneCover hY hfar).2.2.2

end CoreLean.WilsonLoop
