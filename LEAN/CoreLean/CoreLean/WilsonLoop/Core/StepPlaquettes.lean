module

public import CoreLean.StepPlaquettesArith
public import CoreLean.WilsonLoop.Core.BondDeviationNorm
public import CoreLean.WilsonLoop.Core.SequenceSpacingDistance
public import CoreLean.WilsonLoop.Core.TreatedCoupling
public import CoreLean.WilsonLoop.Core.TwoMinimisersComparison
public import CoreLean.WilsonLoop.GaugeGroup.LogChartAnalytic

/-!
# The plaquettes of a background along the steps — `lem:step-plaquettes`

The Core's `lem:step-plaquettes` bounds the change of the plaquettes of the background at a step
from the order `n`: the minimal configurations `U_n` and `U_{n+1}` of the old and of the new
sequence on one support `W` are both critical for the old sequence (`prop:comparison`(i)), with data
`V^o` and `V' = e^{iB} V^o`, where `B = (1/i) log(V^{(n)} V_n⁻¹)` on the bonds `𝖻(𝒪)` of the layer
`n` which the step adds and `B = 0` elsewhere; `lem:two-minimisers`(ii), with `S₂ = 𝖻(𝒪)`,
`b₁ = 0` and `b₂ = 4 C₁₂ ε`, and the distance `d(p, S₂) ≥ 27 M_c max {n - j - 2, 0}` of
`lem:distance`(ii) give, for a plaquette `p` with corners in the layers `j` and `j + 1`,

`(a_j/a_0)² |U_{n+1}(∂p) - 1| ≤ (a_j/a_0)² |U_n(∂p) - 1| + C₃₄ L^{-16 max {n-j-2, 0}} ε`,

`C₃₄ = 4 C_p C_c C₁₂` (`eq:step-plaquettes`).

This file proves the lemma from `lem:two-minimisers`(ii)
(`MinimiserConstants.TwoMinimisersComparison`) for two configurations critical for one sequence,
the part of the Core's proof after `prop:comparison`(i): the function `B`, its bound, and the
distance.

## Main statements

* `MinimiserConstants.TwoMinimisersComparison.plaqDev_le_of_bondDeviation_le`:
  `lem:two-minimisers`(ii) for data which agree off a set of bonds and deviate by at most `β` on it.
* `MinimiserConstants.TwoMinimisersComparison.plaqDev_le_of_bondDeviation`: `lem:two-minimisers`(ii)
  with the data of two critical configurations which differ on a set `𝒪` of bonds by at most `c`
  in the deviation: the plaquettes at a weighted distance `d` from `𝒪` change by at most
  `20 C_c e^{-δ₂ d/2} c`.  It serves `lem:step-plaquettes` and `lem:join-plaquettes`.
* `MinimiserConstants.TwoMinimisersComparison.stepPlaquettes`: **`lem:step-plaquettes`** for two
  critical configurations of one sequence whose data differ on a set `𝒪` of bonds of the layers
  with their ends in `Ω_n`, by at most `C₁₂ ε` in the deviation.
* `Scales.exp_neg_half_mul_le_inv_pow`: `e^{-½ δ₂ RM m} ≤ L^{-16 m}`, from upstream's
  `StepPlaquettesArith.rate`.
* `DomainSeq.mul_sub_le_siteDist`: the weighted distance from a site of a scale at most `j + 1` to
  a site of a scale at least `n` is at least `RM (n - j - 2)` (`lem:distance`(ii)).

## Implementation notes

* **The sets of bonds.**  The Core's `S₂ = 𝖻(𝒪)` is a set of bonds of the layer `n` of the old
  sequence with their ends in `Ω_n`.  The lemma here takes a set `𝒪` of bonds of every layer, with
  their ends in `Ω_n`; at a step it is `𝖻(𝒪)` at the index `n` and empty elsewhere.
* **The logarithm.**  The Core reads `B(b) = (1/i) log(V^{(n)}(b) V_n(b)⁻¹)` in `𝔤` with
  `‖B(b)‖ ≤ 4 C₁₂ ε` "for `C₁₂ ε ≤ ¼`".  The logarithm of `lem:logarithm` is in `𝔤` on the ball of
  the radius `r_G` (`expChart_logChart`), with `‖B(b)‖ ≤ (π/2) C₁₂ ε`
  (`norm_val_logChart_le`); the lemma asks `C₁₂ ε ≤ r_G`, which the Core's
  `4 C₁₂ ε ≤ 8 C_s B₃ a_∘ ≤ r_G` (`eq:step-plaquettes-data`, `eq:a-star`) gives, the threshold
  `a_∘` of `LocalisedBackgroundConstants` not carrying the bound `8 C_s B₃ a_∘ ≤ r_G` of
  `eq:a-star`.
* **The rate.**  The Core's `½ δ₂ ≥ 2 δ_⋆` with `27 δ_⋆ M_c ≥ 8 log L` (`def:minimal-sequence`)
  is asked as `32 log L ≤ 27 δ₂ M_c`, its consequence which the proof reads.

## References

* Core, `lem:step-plaquettes`, `eq:step-plaquettes-data`, `eq:step-plaquettes`,
  `lem:two-minimisers`(ii), `lem:distance`(ii), `prop:comparison`(i), `def:minimal-sequence`,
  `lem:logarithm`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator ENNReal
open _root_.CoreLean.GaugeGroup

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

/-- **The weighted distance between the layers** (Core, `lem:distance`(ii), as the proof of
`lem:step-plaquettes` reads it): from a site of a scale `j(x) ≤ j + 1` to a site of a scale
`j(y) ≥ n` the weighted distance is at least `RM (n - j - 2)`, with the truncated difference
`n - j - 2 = max {n - j - 2, 0}`, by `|j(x) - j(y)| ≤ 1 + d(x, y)/(RM)` (`abs_sc_sub_sc_le`). -/
theorem mul_sub_le_siteDist {j n : ℕ} {x y : Site S.size} (hx : D.toDomSeq.sc x ≤ j + 1)
    (hy : n ≤ D.toDomSeq.sc y) :
    (R : ℝ) * (S.L : ℝ) ^ e * ((n - j - 2 : ℕ) : ℝ) ≤ D.siteDist x y := by
  rcases Nat.lt_or_ge n (j + 2) with hn | hn
  · rw [Nat.sub_sub, Nat.sub_eq_zero_of_le hn.le, Nat.cast_zero, mul_zero]
    exact D.siteDist_nonneg x y
  have hϱ : (0 : ℝ) < R * (S.L : ℝ) ^ e := by
    have : (0 : ℝ) < R := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne R))
    have : (0 : ℝ) < S.L := Nat.cast_pos.2 S.L_pos
    positivity
  have h := (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (D.abs_sc_sub_sc_le x y))
  have hx' : (D.toDomSeq.sc x : ℝ) ≤ j + 1 := by exact_mod_cast hx
  have hy' : (n : ℝ) ≤ D.toDomSeq.sc y := by exact_mod_cast hy
  have hm : ((n - j - 2 : ℕ) : ℝ) ≤ D.siteDist x y / (R * (S.L : ℝ) ^ e) := by
    rw [Nat.sub_sub, Nat.cast_sub hn]
    push_cast
    linarith
  rw [le_div_iff₀ hϱ] at hm
  linarith

end DomainSeq

/-- **`e^{-½ δ₂ RM m} ≤ L^{-16 m}`** (Core, the proof of `lem:step-plaquettes`): for a sequence
with `RM ≥ 27 M_c` and the rate `32 log L ≤ 27 δ₂ M_c` (`½ δ₂ ≥ 2 δ_⋆`, `27 δ_⋆ M_c ≥ 8 log L`,
`def:minimal-sequence`): upstream's `StepPlaquettesArith.rate` with `δ_⋆ = δ₂/4`, and
`RM ≥ 27 M_c`. -/
theorem Scales.exp_neg_half_mul_le_inv_pow (S : Scales) {e R eMc : ℕ} (hR : 27 ≤ R)
    (heMc : eMc ≤ e) {δ₂ : ℝ} (hδ₂ : 0 < δ₂)
    (hδ : 32 * Real.log S.L ≤ 27 * δ₂ * (S.L : ℝ) ^ eMc) (m : ℕ) :
    Real.exp (-(δ₂ / 2 * ((R : ℝ) * (S.L : ℝ) ^ e * m))) ≤ ((S.L : ℝ) ^ (16 * m))⁻¹ := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hRM : 27 * (S.L : ℝ) ^ eMc ≤ R * (S.L : ℝ) ^ e :=
    mul_le_mul (by exact_mod_cast hR) (pow_le_pow_right₀ hL heMc) (by positivity) (by positivity)
  refine le_trans (Real.exp_le_exp.2 ?_)
    (StepPlaquettesArith.rate (δ₂ := δ₂) (δs := δ₂ / 4) (Mc := (S.L : ℝ) ^ eMc) m hL
      (by linarith) (by positivity) (by linarith))
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_le_mul_of_nonneg_right hRM (mul_nonneg hδ₂.le hm)]

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

namespace MinimiserConstants

variable {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {Kd : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants}

/-- **`lem:two-minimisers`(ii) for data which agree off a set of bonds** (Core): `U₁`, `U₂` as in
the lemma, whose data agree on the bonds of the layers in `W` off a set `𝒪` of bonds and deviate by
at most `β ≤ r_G`, `4 β ≤ 8 C_s B₃ a_∘`, on those in `𝒪`. Then `V₂ = e^{iB} V₁` with `B = 0` off `𝒪`
and `‖B‖_∞ ≤ 4 β` on it (`lem:logarithm`(iii)), and for a plaquette `p` at the weighted distance at
least `d` from the ends of these bonds

`(a_j/a_0)² |U₂(∂p) - 1| ≤ (a_j/a_0)² |U₁(∂p) - 1| + 10 C_c e^{-½ δ₂ d} 4 β`. -/
theorem TwoMinimisersComparison.plaqDev_le_of_bondDeviation_le
    (h : K.TwoMinimisersComparison hr hG eMc Kd Q) {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {heM₁ : K.eM₁ ≤ S.mT + S.k}
    (W : D.Support K.eM₁ heM₁ K.R₂) (hD : K.Fits D) (heMc : eMc ≤ e) (hR : 27 ≤ R)
    {V₁ V₂ : Data G S} {U₁ U₂ : SupportField G W.sites}
    (hU₁ : IsCritical hr D W.sites hG K.a₀v V₁ U₁) (hU₂ : IsCritical hr D W.sites hG K.a₀v V₂ U₂)
    (hV₁ : IsRegularData hr D W.sites V₁ (K.εStar Kd eMc))
    (O : (i : ℕ) → Set (Fin 4 × Site (S.cellNum i)))
    (hV : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∉ O i →
      (S.cells i hi).centre b.2 ∈ W.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W.sites →
        V₂ i b.1 b.2 = V₁ i b.1 b.2)
    {β : ℝ} (hβ : 0 ≤ β)
    (hdev : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ O i →
      (S.cells i hi).centre b.2 ∈ W.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W.sites →
        bondDeviation (V₁ i) (V₂ i) b ≤ ENNReal.ofReal β)
    (hβr : β ≤ r) (hsmall : 4 * β ≤ 8 * Q.Cs * K.B₃ * Q.aCirc) {j : ℕ}
    {x : Site S.size} {μ ν : Fin 4} {d : ℝ} (hW : plaqCorners x μ ν ⊆ W.sites)
    (hj : ∀ z ∈ plaqCorners x μ ν, j ≤ D.toDomSeq.sc z)
    (hp : ((S.L : ℝ) ^ j) ^ 2 * plaqDev (U₁.extend V₁.background) (x, μ, ν) ≤
      twoMinimisersThreshold N)
    (hd : ∀ z ∈ plaqCorners x μ ν, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ O i →
      (S.cells i hi).centre b.2 ∈ W.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W.sites →
        ∀ y ∈ bondEnds b,
          d ≤ D.siteDist (SmallFieldBlocks.bc D.toDomSeq z) ((S.cells i hi).centre y)) :
    ((S.L : ℝ) ^ j) ^ 2 * plaqDev (U₂.extend V₂.background) (x, μ, ν) ≤
      ((S.L : ℝ) ^ j) ^ 2 * plaqDev (U₁.extend V₁.background) (x, μ, ν) +
        10 * Q.Cc * (Real.exp (-(Q.δ₂ / 2 * d)) * (4 * β)) := by
  -- the bonds of `𝒪` in `W`, and the deviation `‖V₂(b) V₁(b)⁻¹ - 1‖ ≤ β` on them
  set O' : (i : ℕ) → Set (Fin 4 × Site (S.cellNum i)) := fun i ↦ {b | ∃ hi : i ≤ S.k, b ∈ O i ∧
    (S.cells i hi).centre b.2 ∈ W.sites ∧ (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W.sites}
    with hO'
  have hdev' : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ O' i →
      ‖(((V₂ i b.1 b.2 * (V₁ i b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ β :=
    fun i hi b hb ⟨_, hbO, hb₁, hb₂⟩ ↦ by
      have := hdev i hi b hb hbO hb₁ hb₂
      rwa [bondDeviation_comm, bondDeviation_le_ofReal_iff hβ] at this
  -- the function `B = (1/i) log(V₂ V₁⁻¹)` on these bonds, `0` elsewhere
  classical
  set B : (i : ℕ) → Fin 4 × Site (S.cellNum i) → LieSpace hG := fun i b ↦
    if b ∈ O' i then LieSpace.logChart hG (V₂ i b.1 b.2 * (V₁ i b.1 b.2)⁻¹) else 0 with hB
  have hEq : V₂.EqOnLayers D W.sites (Data.expMul hG B V₁) := by
    refine ⟨fun i hi b hb hb₁ hb₂ ↦ ?_⟩
    rw [Data.expMul_apply, hB]
    by_cases hbO : b ∈ O' i
    · simp only [Prod.mk.eta, hbO, ↓reduceIte]
      rw [LieSpace.expChart_logChart hG hr ((hdev' i hi b hb hbO).trans hβr), inv_mul_cancel_right]
    · simp only [Prod.mk.eta, hbO, ↓reduceIte, LieSpace.expChart_zero, one_mul]
      exact hV i hi b hb (fun h ↦ hbO ⟨hi, h, hb₁, hb₂⟩) hb₁ hb₂
  have hB₁ : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∉ O' i →
      ‖LieSpace.val (B i b)‖ ≤ 0 := fun i hi b hb hbO ↦ by
    simp [hB, hbO]
  have hB₂ : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ O' i →
      ‖LieSpace.val (B i b)‖ ≤ 4 * β := fun i hi b hb hbO ↦ by
    have hd := hdev' i hi b hb hbO
    simp only [hB, hbO, ↓reduceIte]
    refine (LieSpace.norm_val_logChart_le hG hr (hd.trans hβr)).trans ?_
    have hπ : Real.pi / 2 ≤ 4 := by linarith [Real.pi_le_four]
    nlinarith [norm_nonneg ((((V₂ i b.1 b.2 * (V₁ i b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1)]
  simpa only [zero_add] using h W hD heMc hR hU₁ hU₂ hV₁ B O' 0 (4 * β) le_rfl (by positivity) hEq
    hB₁ hB₂ (by linarith) j x μ ν d hW hj hp
    fun z hz i hi b hb ⟨_, hbO, hb₁, hb₂⟩ ↦ hd z hz i hi b hb hbO hb₁ hb₂

/-- **`lem:two-minimisers`(ii) for data which differ on a set of bonds by a small deviation**
(Core, the step of the proofs of `lem:step-plaquettes` and `lem:join-plaquettes` which forms the
function `B`).  Let `D` be a sequence with a block size `M ≥ M_c` and a separation `R ≥ 27` which
fits the numbers `K`, `W` a support of it, and `U₁`, `U₂` configurations on `W` critical in
`𝔘_W(a^v_0)` for data `V₁`, `V₂`, with `V₁` regular with the constant `ε_⋆`.  Let the data agree on
the bonds of the layers in `W` off a set `𝒪` of bonds, and let `‖V₁(b) V₂(b)⁻¹ - 1‖ ≤ c` on `𝒪`,
with `c ≤ r_G` and `2 c ≤ 8 C_s B₃ a_∘`.  Then `V₂ = e^{iB} V₁` with `B = (1/i) log(V₂ V₁⁻¹)` on
`𝒪` and `B = 0` elsewhere, `‖B‖ ≤ (π/2) c ≤ 2 c` (`lem:logarithm`(iii)), and for a plaquette `p` of
`W` with corners in the layers of indices at least `j`, `(a_j/a_0)² |U₁(∂p) - 1| ≤ c_p`, and a
number `d` at most the weighted distance from the corners to the ends of the bonds of `𝒪`,

`(a_j/a_0)² |U₂(∂p) - 1| ≤ (a_j/a_0)² |U₁(∂p) - 1| + 2 C_p C_c e^{-½ δ₂ d} c`

(`eq:two-minimisers` with `S₂ = 𝒪`, `b₁ = 0` and `b₂ = 2 c`; `C_p = 10`). -/
theorem TwoMinimisersComparison.plaqDev_le_of_bondDeviation
    (h : K.TwoMinimisersComparison hr hG eMc Kd Q) {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    [NeZero R] {D : DomainSeq S e he R} {heM₁ : K.eM₁ ≤ S.mT + S.k}
    (W : D.Support K.eM₁ heM₁ K.R₂) (hD : K.Fits D) (heMc : eMc ≤ e) (hR : 27 ≤ R)
    {V₁ V₂ : Data G S} {U₁ U₂ : SupportField G W.sites}
    (hU₁ : IsCritical hr D W.sites hG K.a₀v V₁ U₁) (hU₂ : IsCritical hr D W.sites hG K.a₀v V₂ U₂)
    (hV₁ : IsRegularData hr D W.sites V₁ (K.εStar Kd eMc))
    (O : (i : ℕ) → Set (Fin 4 × Site (S.cellNum i)))
    (hV : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∉ O i →
      (S.cells i hi).centre b.2 ∈ W.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W.sites →
        V₂ i b.1 b.2 = V₁ i b.1 b.2)
    {c : ℝ} (hc : 0 ≤ c)
    (hdev : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ O i →
      bondDeviation (V₁ i) (V₂ i) b ≤ ENNReal.ofReal c)
    (hr' : c ≤ r) (hsmall : 2 * c ≤ 8 * Q.Cs * K.B₃ * Q.aCirc) {j : ℕ}
    {x : Site S.size} {μ ν : Fin 4} (hW : plaqCorners x μ ν ⊆ W.sites)
    (hj : ∀ z ∈ plaqCorners x μ ν, j ≤ D.toDomSeq.sc z)
    (hp : ((S.L : ℝ) ^ j) ^ 2 * plaqDev (U₁.extend V₁.background) (x, μ, ν) ≤
      twoMinimisersThreshold N) {d : ℝ}
    (hd : ∀ z ∈ plaqCorners x μ ν, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ O i →
      ∀ y ∈ bondEnds b,
        d ≤ D.siteDist (SmallFieldBlocks.bc D.toDomSeq z) ((S.cells i hi).centre y)) :
    ((S.L : ℝ) ^ j) ^ 2 * plaqDev (U₂.extend V₂.background) (x, μ, ν) ≤
      ((S.L : ℝ) ^ j) ^ 2 * plaqDev (U₁.extend V₁.background) (x, μ, ν) +
        20 * Q.Cc * Real.exp (-(Q.δ₂ / 2 * d)) * c := by
  -- the deviation `‖V₂(b) V₁(b)⁻¹ - 1‖ ≤ c` on `𝒪`
  have hdev' : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ O i →
      ‖(((V₂ i b.1 b.2 * (V₁ i b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ c :=
    fun i hi b hb hbO ↦ by
      have := hdev i hi b hb hbO
      rwa [bondDeviation_comm, bondDeviation_le_ofReal_iff hc] at this
  -- the function `B = (1/i) log(V₂ V₁⁻¹)` on `𝒪`, `0` elsewhere
  classical
  set B : (i : ℕ) → Fin 4 × Site (S.cellNum i) → LieSpace hG := fun i b ↦
    if b ∈ O i then LieSpace.logChart hG (V₂ i b.1 b.2 * (V₁ i b.1 b.2)⁻¹) else 0 with hB
  have hEq : V₂.EqOnLayers D W.sites (Data.expMul hG B V₁) := by
    refine ⟨fun i hi b hb hb₁ hb₂ ↦ ?_⟩
    rw [Data.expMul_apply, hB]
    by_cases hbO : b ∈ O i
    · simp only [Prod.mk.eta, hbO, ↓reduceIte]
      rw [LieSpace.expChart_logChart hG hr ((hdev' i hi b hb hbO).trans hr'), inv_mul_cancel_right]
    · simp only [Prod.mk.eta, hbO, ↓reduceIte, LieSpace.expChart_zero, one_mul]
      exact hV i hi b hb hbO hb₁ hb₂
  have hB₁ : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∉ O i →
      ‖LieSpace.val (B i b)‖ ≤ 0 := fun i hi b hb hbO ↦ by
    simp [hB, hbO]
  have hB₂ : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ O i →
      ‖LieSpace.val (B i b)‖ ≤ 2 * c := fun i hi b hb hbO ↦ by
    have hd := hdev' i hi b hb hbO
    simp only [hB, hbO, ↓reduceIte]
    refine (LieSpace.norm_val_logChart_le hG hr (hd.trans hr')).trans ?_
    have hπ : Real.pi / 2 ≤ 2 := by linarith [Real.pi_le_four]
    nlinarith [norm_nonneg ((((V₂ i b.1 b.2 * (V₁ i b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1)]
  refine (h W hD heMc hR hU₁ hU₂ hV₁ B O 0 (2 * c) le_rfl (by positivity) hEq hB₁ hB₂
    (by linarith) j x μ ν d hW hj hp hd).trans_eq ?_
  ring

/-- **`lem:step-plaquettes` from `lem:two-minimisers`(ii)** (Core, `eq:step-plaquettes`).  Let `D`
be a sequence with a block size `M ≥ M_c` and a separation `R ≥ 27` which fits the numbers `K`, `W`
a support of it, and `U₁`, `U₂` configurations on `W` critical in `𝔘_W(a^v_0)` for data `V₁`, `V₂`
(at a step: the old minimiser `U_n` for the data `V^o` of the old sequence, and the new minimiser
`U_{n+1}`, critical for the old sequence with its averages `V'` by `prop:comparison`(i)), with `V₁`
regular with the constant `ε_⋆`.  Let the data agree on the bonds of the layers in `W` off a set `𝒪`
of bonds whose ends lie in `Ω_n` (at a step, the bonds `𝖻(𝒪)` of the layer `n`), and let
`‖V₁(b) V₂(b)⁻¹ - 1‖ ≤ C₁₂ ε` on `𝒪` (`eq:step-plaquettes-data`), with `C₁₂ ε ≤ r_G` and
`4 C₁₂ ε ≤ 8 C_s B₃ a_∘`.  Then for `j ≤ n` and a plaquette `p` of `W` with corners in the layers
`j` and `j + 1` and `(a_j/a_0)² |U₁(∂p) - 1| ≤ c_p`,

`(a_j/a_0)² |U₂(∂p) - 1| ≤ (a_j/a_0)² |U₁(∂p) - 1| + C₃₄ L^{-16 max {n-j-2, 0}} ε`,

`C₃₄ = 4 C_p C_c C₁₂ = 40 C_c C₁₂` (with `oldLayerDecay`), if `32 log L ≤ 27 δ₂ M_c`. -/
theorem TwoMinimisersComparison.stepPlaquettes (h : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (hδ : 32 * Real.log L ≤ 27 * Q.δ₂ * (L : ℝ) ^ eMc) {S : Scales} (hSL : S.L = L) {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {heM₁ : K.eM₁ ≤ S.mT + S.k}
    (W : D.Support K.eM₁ heM₁ K.R₂) (hD : K.Fits D) (heMc : eMc ≤ e) (hR : 27 ≤ R)
    {V₁ V₂ : Data G S} {U₁ U₂ : SupportField G W.sites}
    (hU₁ : IsCritical hr D W.sites hG K.a₀v V₁ U₁) (hU₂ : IsCritical hr D W.sites hG K.a₀v V₂ U₂)
    (hV₁ : IsRegularData hr D W.sites V₁ (K.εStar Kd eMc)) {n : ℕ}
    (O : (i : ℕ) → Set (Fin 4 × Site (S.cellNum i)))
    (hO : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ O i → ∀ y ∈ bondEnds b,
      n ≤ D.toDomSeq.sc ((S.cells i hi).centre y))
    (hV : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∉ O i →
      (S.cells i hi).centre b.2 ∈ W.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W.sites →
        V₂ i b.1 b.2 = V₁ i b.1 b.2)
    {C₁₂ ε : ℝ} (hC₁₂ε : 0 ≤ C₁₂ * ε)
    (hdev : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ O i →
      bondDeviation (V₁ i) (V₂ i) b ≤ ENNReal.ofReal (C₁₂ * ε))
    (hr' : C₁₂ * ε ≤ r) (hsmall : 4 * (C₁₂ * ε) ≤ 8 * Q.Cs * K.B₃ * Q.aCirc) {j : ℕ}
    {x : Site S.size} {μ ν : Fin 4} (hW : plaqCorners x μ ν ⊆ W.sites)
    (hj : ∀ z ∈ plaqCorners x μ ν, j ≤ D.toDomSeq.sc z ∧ D.toDomSeq.sc z ≤ j + 1)
    (hp : ((S.L : ℝ) ^ j) ^ 2 * plaqDev (U₁.extend V₁.background) (x, μ, ν) ≤
      twoMinimisersThreshold N) :
    ((S.L : ℝ) ^ j) ^ 2 * plaqDev (U₂.extend V₂.background) (x, μ, ν) ≤
      ((S.L : ℝ) ^ j) ^ 2 * plaqDev (U₁.extend V₁.background) (x, μ, ν) +
        40 * Q.Cc * C₁₂ * oldLayerDecay S.L n j * ε := by
  -- the distance from the corners of `p` to the ends of the bonds of `𝒪`
  set m := n - j - 2
  have hdist : ∀ z ∈ plaqCorners x μ ν, ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ O i →
      ∀ y ∈ bondEnds b, (R : ℝ) * (S.L : ℝ) ^ e * m ≤
        D.siteDist (SmallFieldBlocks.bc D.toDomSeq z) ((S.cells i hi).centre y) :=
    fun z hz i hi b hb hbO y hy ↦ by
      refine D.mul_sub_le_siteDist ?_ (hO i hi b hb hbO y hy)
      rw [D.bc_toDomSeq_eq_centre_cubeOf, D.sc_centre_cubeOf le_rfl]
      exact (hj z hz).2
  have h₂ := h.plaqDev_le_of_bondDeviation_le W hD heMc hR hU₁ hU₂ hV₁ O hV hC₁₂ε
    (fun i hi b hb hbO _ _ ↦ hdev i hi b hb hbO) hr' hsmall hW (fun z hz ↦ (hj z hz).1) hp
    fun z hz i hi b hb hbO _ _ ↦ hdist z hz i hi b hb hbO
  have hexp := S.exp_neg_half_mul_le_inv_pow hR heMc Q.δ₂_pos (hSL ▸ hδ) m
  have hCc := Q.Cc_nonneg
  have hpow : (0 : ℝ) ≤ ((S.L : ℝ) ^ (16 * m))⁻¹ := by positivity
  calc _ ≤ _ := h₂
    _ ≤ ((S.L : ℝ) ^ j) ^ 2 * plaqDev (U₁.extend V₁.background) (x, μ, ν) +
        10 * Q.Cc * (((S.L : ℝ) ^ (16 * m))⁻¹ * (4 * (C₁₂ * ε))) := by
      gcongr
    _ = _ := by rw [oldLayerDecay]; ring

end MinimiserConstants

end WilsonLoop

end CoreLean
