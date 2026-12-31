module

public import CoreLean.RetainedGlobalHolder
public import CoreLean.RetainedLandauGaugeData
public import CoreLean.WilsonLoop.Core.BlockGradAtGaugeField
public import CoreLean.WilsonLoop.Core.PairSpaceGauge

/-!
# Fields with a Hölder continuous curvature on a sequence of domains — `S-eq:holder-curvature`

The Supplement (`S-sec:holder-landau`) brings a gauge field into the Landau gauge of a regular field
under a hypothesis on its curvature in place of its current: at each site `x`, with the spacing
`a(x) = a_{j(x)}` of its layer, the curvature `F(W)` is at most `α a(x)⁻²`, and its transported
difference between `x` and a site `x'` within `a(x)` is at most `α a(x)⁻² (|x - x'|₁ / a(x))^β`.
This file defines the condition, first for an arbitrary family of matrix fields, and bounds the
local Hölder norm of the Core (`C-eq:local-holder-norm`) under it.

## Main definitions

* `LayerHolderBound S V f β α`: the condition for the components of a family `f`, with the
  transports of `V`.
* `HolderCurvature S hG W β α`: the condition for the curvature of `W` (`S-eq:holder-curvature`).
* `PlaquetteRegular S G U α`: values in `G` and the first bound of `C-eq:plaquette-regular`.

## Main statements

* `LayerHolderBound.truncate`, `HolderCurvature.truncate`, `PlaquetteRegular.truncate`: the
  conditions pass to the truncated sequences.
* `HolderCurvature.gauge`, `PlaquetteRegular.gauge`: they are invariant under gauge transformations
  with values in `G`.
* `HolderCurvature.landauLocalHolderNorm_le`: for `W = e^{ia₀A}U₀` with `a(x)‖A(x)‖ ≤ α₂` and
  `32 L α₂ ≤ 1`, the norm `‖F(W)‖_{β,(-2),1}` with the transports of `U₀` is at most `3L³α`.

## Implementation notes

The source joins two sites of an expanded block by a path cut into at most `L` pieces.  Instead we
distinguish two cases: within the spacing of the first site the hypothesis applies, and beyond it
the distance is at least the fraction `1/L` of the unit of the block, so that twice the supremum is
enough.

The hypothesis `HolderAt` of `Transports.local_holder` in `DivergenceConversion` requires the
bound at each scale at all sites. Here the first site determines the scale, so the hypothesis
at a larger scale need not hold.

`WilsonLoop.HolderBoundOn` is the Hölder half of the condition in one unit on finite sets of sites
(`LayerHolderBound.holderBoundOn`).

## References

* Supplement, `S-sec:holder-landau`, `S-eq:holder-curvature`, the proof of `S-lem:holder-landau`.
* Core, `C-def:weights`(iii), `C-eq:local-holder-norm`, `C-eq:plaquette-regular`,
  `C-eq:transport-comparison`, `C-eq:current-covariance`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom SequenceAverages PairConcrete WalkLocal Transports LatticePaths

variable {N : ℕ} {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-! ### The transports of a moved configuration -/

/-- **The transports of `e^{ia₀A}U₀` and `U₀`** (`C-eq:transport-comparison`): for `a(x)‖A(x)‖ ≤ α₂`
with `32 L α₂ ≤ 1`, they differ along a shortest path of length `d ≤ a(y)` which begins within the
spacing `a(y)` of `y` by at most `d / a(y)`. -/
theorem norm_Ad_hol_moveC_sub_le {U₀ : Config N (SequenceAverages.N0 S)}
    (hU₀ : LatticeKappa.IsGField G U₀) (hRM : 3 * S.L ≤ S.R * S.L ^ S.mM)
    {A : Form1 N (SequenceAverages.N0 S)} {α₂ : ℝ}
    (hA : ∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ α₂) (hα₂ : 32 * S.L * α₂ ≤ 1)
    {x x' y : Fine} {γ : List (Bond (SequenceAverages.N0 S))} (hγ : IsShortest x x' γ)
    (hx : dinf x y ≤ S.L ^ S.toDomSeq.sc y) (hd : d1 x x' ≤ S.L ^ S.toDomSeq.sc y) (Z : Mat) :
    ‖Ad ((AverageHolo.moveC U₀ (aC S • A)).hol γ) Z - Ad (U₀.hol γ) Z‖ ≤
      d1 x x' / (S.L : ℝ) ^ S.toDomSeq.sc y * ‖Z‖ := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hreg : RegA S.toDomSeq (aC S • A) α₂ := by
    intro i _ μ z hz _
    have hle : a0 S * (S.L : ℝ) ^ i ≤ vectorBlockSpacing S z :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hL ((S.toDomSeq.mem_iff z i).1 hz)) (a0_pos S).le
    rw [toDomSeq_L, le_div_iff₀ (by positivity), Pi.smul_apply, Pi.smul_apply, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
    calc a0 S * ‖A μ z‖ * (S.L : ℝ) ^ i = a0 S * (S.L : ℝ) ^ i * ‖A μ z‖ := by ring
      _ ≤ vectorBlockSpacing S z * ‖A μ z‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ ≤ α₂ := hA μ z
  have hmove : expMul 1 (aC S • A) U₀ = AverageHolo.moveC U₀ (aC S • A) := by
    funext μ z
    simp only [expMul, AverageHolo.moveC, mul_one]
  have h := (transports_near S.toDomSeq normLike_opNorm
    (by rw [toDomSeq_L, toDomSeq_RM]; exact_mod_cast hRM) (aC S • A) U₀
    (fun μ z ↦ G.unitary _ (hU₀ μ z)) hα₂ hreg (S.toDomSeq.sc_le y) hγ.1 (hγ.2.2.trans_le hd)
    (Or.inl rfl) (S.toDomSeq.mem_sc y) hx Z).2
  rw [hmove, hγ.2.2, toDomSeq_L] at h
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) ?_)
    (norm_nonneg _))
  linarith only [hα₂]

/-! ### The bound for a family of matrix fields -/

/-- **A family of matrix fields is bounded and Hölder continuous at the scale of the layers**, at
the order `-2` and with the transports of `V`: the condition of `S-eq:holder-curvature` for the
components of `f` in the place of those of the curvature.  The spacing `a(x)` is that of the layer
of the first site. -/
structure LayerHolderBound (S : SeqDom) (V : Config N (SequenceAverages.N0 S)) {ι : Type*}
    (f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (β α : ℝ) : Prop where
  /-- `a(x)² ‖f(x)‖ ≤ α`. -/
  norm_le : ∀ i x, vectorBlockSpacing S x ^ 2 * ‖f i x‖ ≤ α
  /-- `a(x)² ‖Ad_{V(γ)} f(x') - f(x)‖ ≤ α (|x - x'|₁ / a(x))^β` for `|x - x'|₁ ≤ a(x)`. -/
  holder : ∀ i x x' γ, IsShortest x x' γ → a0 S * d1 x x' ≤ vectorBlockSpacing S x →
    vectorBlockSpacing S x ^ 2 * ‖Ad (V.hol γ) (f i x') - f i x‖ ≤
      α * (a0 S * d1 x x' / vectorBlockSpacing S x) ^ β

namespace LayerHolderBound

variable {V : Config N (SequenceAverages.N0 S)} {ι : Type*}
  {f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {β β' α α' : ℝ}

/-- The constant of a bound of a nonempty family is nonnegative. -/
theorem nonneg (h : LayerHolderBound S V f β α) (i : ι) : 0 ≤ α :=
  (by positivity : (0 : ℝ) ≤ _).trans (h.norm_le i 0)

/-- The bound weakens as the constant grows and as the exponent decreases. -/
theorem mono (h : LayerHolderBound S V f β α) (hα : α ≤ α') (hβ' : 0 ≤ β') (hβ : β' ≤ β) :
    LayerHolderBound S V f β' α' where
  norm_le i x := (h.norm_le i x).trans hα
  holder i x x' γ hγ hd := by
    have ha := vectorBlockSpacing_pos S x
    have hq : 0 ≤ a0 S * d1 x x' / vectorBlockSpacing S x :=
      div_nonneg (mul_nonneg (a0_pos S).le (Nat.cast_nonneg _)) ha.le
    exact (h.holder i x x' γ hγ hd).trans (mul_le_mul hα
      (Real.rpow_le_rpow_of_exponent_ge' hq ((div_le_one ha).2 hd) hβ' hβ)
      (Real.rpow_nonneg hq _) ((h.nonneg i).trans hα))

/-- **The bound passes to a sequence with smaller spacings** (the remark after
`S-eq:holder-curvature`): the left sides decrease with the spacing, the quotient `|x - x'|₁ / a`
increases, and fewer pairs are compared. -/
theorem truncate (h : LayerHolderBound S V f β α) (hβ : 0 ≤ β) (m : ℕ) :
    LayerHolderBound (S.truncate m) V f β α where
  norm_le i x := by
    have hle : vectorBlockSpacing (S.truncate m) x ≤ vectorBlockSpacing S x :=
      RetainedUnit.vectorBlockSpacing_oldSeq_le S m x
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (vectorBlockSpacing_pos _ x).le hle 2)
      (norm_nonneg _)).trans (h.norm_le i x)
  holder i x x' γ hγ hd := by
    have ha := vectorBlockSpacing_pos (S.truncate m) x
    have hle : vectorBlockSpacing (S.truncate m) x ≤ vectorBlockSpacing S x :=
      RetainedUnit.vectorBlockSpacing_oldSeq_le S m x
    have hd₀ : 0 ≤ a0 S * d1 x x' := mul_nonneg (a0_pos S).le (Nat.cast_nonneg _)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hle 2) (norm_nonneg _)).trans
      ((h.holder i x x' γ hγ (hd.trans hle)).trans (mul_le_mul_of_nonneg_left ?_ (h.nonneg i)))
    exact Real.rpow_le_rpow (div_nonneg hd₀ (vectorBlockSpacing_pos S x).le)
      (div_le_div_of_nonneg_left hd₀ ha hle) hβ

/-- The bound is invariant under gauge transformations with values in `G` (`C-lem:covariance`). -/
theorem gauge (h : LayerHolderBound S V f β α) {u : Fine → GLN} (hu : ∀ x, u x ∈ G.carrier) :
    LayerHolderBound S (V.gauge u) (fun i x ↦ Ad (u x) (f i x)) β α where
  norm_le i x := by
    rw [GaugeGroup.opNorm_Ad (hu x)]
    exact h.norm_le i x
  holder i x x' γ hγ hd := by
    rw [Ad_hol_gauge_sub hγ.isPathFromTo, GaugeGroup.opNorm_Ad (hu x)]
    exact h.holder i x x' γ hγ hd

/-- On sites of one layer the condition contains the Hölder bound in the unit of the layer
(`HolderBoundOn`, Core `C-def:local-divergence-form`), for all cells. -/
theorem holderBoundOn (h : LayerHolderBound S V f β α) {X T : Finset Fine} {m : ℕ}
    (hT : ∀ x ∈ T, S.toDomSeq.sc x = m) (cell : ι → Set (Fin 4 → ℤ)) :
    HolderBoundOn V X T (S.L ^ m) cell f (α / (a0 S * (S.L : ℝ) ^ m) ^ 2) β := by
  intro i x x' γ hx _ hγ _ hd _
  have ha : vectorBlockSpacing S x = a0 S * (S.L : ℝ) ^ m := by rw [vectorBlockSpacing, hT x hx]
  have hd' : (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ m := by exact_mod_cast hd
  have hb := h.holder i x x' γ hγ (ha ▸ mul_le_mul_of_nonneg_left hd' (a0_pos S).le)
  have hpos : 0 < a0 S * (S.L : ℝ) ^ m := ha ▸ vectorBlockSpacing_pos S x
  rw [ha, mul_div_mul_left _ _ (a0_pos S).ne'] at hb
  rw [Nat.cast_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hpos 2), mul_comm]
  exact hb

/-- The supremum in the unit of a site `y` with `a(y) ≤ L a(x)`. -/
theorem sq_mul_norm_le (h : LayerHolderBound S V f β α) {x y : Fine}
    (hxy : vectorBlockSpacing S y ≤ S.L * vectorBlockSpacing S x) (i : ι) :
    vectorBlockSpacing S y ^ 2 * ‖f i x‖ ≤ S.L ^ 2 * α :=
  calc _ ≤ (S.L * vectorBlockSpacing S x) ^ 2 * ‖f i x‖ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (vectorBlockSpacing_pos S y).le hxy 2) (norm_nonneg _)
    _ = S.L ^ 2 * (vectorBlockSpacing S x ^ 2 * ‖f i x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.norm_le i x) (by positivity)

/-! ### The local Hölder norm -/

/-- Within the spacing of `x`, use `S-eq:holder-curvature` at `x` and change transports. -/
theorem norm_Ad_hol_sub_le_of_near (h : LayerHolderBound S V f β α)
    {U₀ : Config N (SequenceAverages.N0 S)} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) {i : ι} {x x' y : Fine}
    {γ : List (Bond (SequenceAverages.N0 S))} (hγ : IsShortest x x' γ)
    (hx : vectorBlockSpacing S y ≤ S.L * vectorBlockSpacing S x)
    (hx' : vectorBlockSpacing S y ≤ S.L * vectorBlockSpacing S x')
    (hd : a0 S * d1 x x' ≤ vectorBlockSpacing S y)
    (hnear : a0 S * d1 x x' ≤ vectorBlockSpacing S x)
    (hT : ‖Ad (V.hol γ) (f i x') - Ad (U₀.hol γ) (f i x')‖ ≤
      a0 S * d1 x x' / vectorBlockSpacing S y * ‖f i x'‖) :
    vectorBlockSpacing S y ^ 2 * ‖Ad (U₀.hol γ) (f i x') - f i x‖ ≤
      2 * S.L ^ 3 * α * (a0 S * d1 x x' / vectorBlockSpacing S y) ^ β := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hα := h.nonneg i
  have hax := vectorBlockSpacing_pos S x
  have hay := vectorBlockSpacing_pos S y
  have hd₀ : 0 ≤ a0 S * d1 x x' := mul_nonneg (a0_pos S).le (Nat.cast_nonneg _)
  have hfx' := h.sq_mul_norm_le hx' i
  set q := a0 S * d1 x x' / vectorBlockSpacing S y with hq
  have hq₀ : 0 ≤ q := div_nonneg hd₀ hay.le
  have hq₁ : q ≤ 1 := (div_le_one hay).2 hd
  have hqβ : q ≤ q ^ β := Real.self_le_rpow_of_le_one hq₀ hq₁ hβ₁
  have hL₃ : (S.L : ℝ) ^ 2 ≤ S.L ^ 3 := pow_le_pow_right₀ hL (by norm_num)
  have hratio : a0 S * d1 x x' / vectorBlockSpacing S x ≤ S.L * q := by
    rw [hq, ← mul_div_assoc, div_le_div_iff₀ hax hay]
    calc a0 S * d1 x x' * vectorBlockSpacing S y
        ≤ a0 S * d1 x x' * (S.L * vectorBlockSpacing S x) := mul_le_mul_of_nonneg_left hx hd₀
      _ = _ := by ring
  have hrβ : (a0 S * d1 x x' / vectorBlockSpacing S x) ^ β ≤ S.L * q ^ β :=
    calc _ ≤ (S.L * q) ^ β := Real.rpow_le_rpow (div_nonneg hd₀ hax.le) hratio hβ
      _ = (S.L : ℝ) ^ β * q ^ β := Real.mul_rpow (by positivity) hq₀
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hL hβ₁) (by positivity)
  have h₁ : vectorBlockSpacing S y ^ 2 * ‖Ad (V.hol γ) (f i x') - f i x‖ ≤
      S.L ^ 3 * α * q ^ β :=
    calc _ ≤ (S.L * vectorBlockSpacing S x) ^ 2 * ‖Ad (V.hol γ) (f i x') - f i x‖ := by gcongr
      _ = S.L ^ 2 * (vectorBlockSpacing S x ^ 2 * ‖Ad (V.hol γ) (f i x') - f i x‖) := by ring
      _ ≤ S.L ^ 2 * (α * (S.L * q ^ β)) := mul_le_mul_of_nonneg_left
        ((h.holder i x x' γ hγ hnear).trans (mul_le_mul_of_nonneg_left hrβ hα)) (by positivity)
      _ = _ := by ring
  have h₂ : vectorBlockSpacing S y ^ 2 * ‖Ad (V.hol γ) (f i x') - Ad (U₀.hol γ) (f i x')‖ ≤
      S.L ^ 3 * α * q ^ β :=
    calc _ ≤ vectorBlockSpacing S y ^ 2 * (q * ‖f i x'‖) := by gcongr
      _ = q * (vectorBlockSpacing S y ^ 2 * ‖f i x'‖) := by ring
      _ ≤ q ^ β * (S.L ^ 3 * α) := mul_le_mul hqβ
        (hfx'.trans (mul_le_mul_of_nonneg_right hL₃ hα)) (by positivity) (by positivity)
      _ = _ := by ring
  calc _ ≤ vectorBlockSpacing S y ^ 2 * (‖Ad (V.hol γ) (f i x') - f i x‖ +
        ‖Ad (V.hol γ) (f i x') - Ad (U₀.hol γ) (f i x')‖) := by
        gcongr
        rw [add_comm, norm_sub_rev (Ad (V.hol γ) (f i x'))]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
        rw [mul_add]
        linarith only [h₁, h₂]

/-- Beyond the spacing of `x`, twice the supremum gives the transported difference bound
of `S-lem:holder-landau` since the distance is at least `a(y) / L`. -/
theorem norm_Ad_hol_sub_le_of_far {U₀ : Config N (SequenceAverages.N0 S)}
    (hU₀ : LatticeKappa.IsGField G U₀) (hβ₁ : β ≤ 1) {i : ι} {x x' y : Fine}
    {γ : List (Bond (SequenceAverages.N0 S))}
    (hfx : vectorBlockSpacing S y ^ 2 * ‖f i x‖ ≤ S.L ^ 2 * α)
    (hfx' : vectorBlockSpacing S y ^ 2 * ‖f i x'‖ ≤ S.L ^ 2 * α)
    (hd : a0 S * d1 x x' ≤ vectorBlockSpacing S y)
    (hfar : vectorBlockSpacing S y ≤ S.L * (a0 S * d1 x x')) :
    vectorBlockSpacing S y ^ 2 * ‖Ad (U₀.hol γ) (f i x') - f i x‖ ≤
      2 * S.L ^ 3 * α * (a0 S * d1 x x' / vectorBlockSpacing S y) ^ β := by
  have hα : 0 ≤ (S.L : ℝ) ^ 2 * α := (by positivity : (0 : ℝ) ≤ _).trans hfx
  have hay := vectorBlockSpacing_pos S y
  have hd₀ : 0 ≤ a0 S * d1 x x' := mul_nonneg (a0_pos S).le (Nat.cast_nonneg _)
  set q := a0 S * d1 x x' / vectorBlockSpacing S y with hq
  have hq₀ : 0 ≤ q := div_nonneg hd₀ hay.le
  have hq₁ : q ≤ 1 := (div_le_one hay).2 hd
  have hqβ : q ≤ q ^ β := Real.self_le_rpow_of_le_one hq₀ hq₁ hβ₁
  have hq' : 1 ≤ S.L * q ^ β := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hqβ (by positivity))
    rw [hq, ← mul_div_assoc, one_le_div hay]
    exact hfar
  have hU : ‖Ad (U₀.hol γ) (f i x')‖ = ‖f i x'‖ :=
    GaugeGroup.opNorm_Ad (WalkFamilies.hol_mem_G G fun t _ ↦ hU₀.val_mem t) _
  calc _ ≤ vectorBlockSpacing S y ^ 2 * (‖f i x'‖ + ‖f i x‖) := by
        gcongr
        exact hU ▸ norm_sub_le _ _
    _ ≤ 2 * S.L ^ 2 * α * 1 := by
        rw [mul_add]
        linarith only [hfx, hfx']
    _ ≤ 2 * S.L ^ 2 * α * (S.L * q ^ β) :=
      mul_le_mul_of_nonneg_left hq' (by rw [mul_assoc]; positivity)
    _ = _ := by ring

/-- **The transported difference on an expanded block, in the unit of the block**
(`S-lem:holder-landau`, the proof): for `y` with `a(y) ≤ L a(x)`, `L a(x')` and two sites at a
distance `d ≤ a(y)`, the transported difference of `f` with the transports of a `G`-valued field
`U₀` is at most `2L³α a(y)⁻² (d / a(y))^β`, if the transports of `V` and `U₀` differ on `f(x')` by
at most `(d / a(y)) ‖f(x')‖`.  Beyond the spacing of `x`, twice the supremum is enough. -/
theorem norm_Ad_hol_sub_le (h : LayerHolderBound S V f β α) {U₀ : Config N (SequenceAverages.N0 S)}
    (hU₀ : LatticeKappa.IsGField G U₀) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) {i : ι} {x x' y : Fine}
    {γ : List (Bond (SequenceAverages.N0 S))} (hγ : IsShortest x x' γ)
    (hx : vectorBlockSpacing S y ≤ S.L * vectorBlockSpacing S x)
    (hx' : vectorBlockSpacing S y ≤ S.L * vectorBlockSpacing S x')
    (hd : a0 S * d1 x x' ≤ vectorBlockSpacing S y)
    (hT : ‖Ad (V.hol γ) (f i x') - Ad (U₀.hol γ) (f i x')‖ ≤
      a0 S * d1 x x' / vectorBlockSpacing S y * ‖f i x'‖) :
    vectorBlockSpacing S y ^ 2 * ‖Ad (U₀.hol γ) (f i x') - f i x‖ ≤
      2 * S.L ^ 3 * α * (a0 S * d1 x x' / vectorBlockSpacing S y) ^ β := by
  by_cases hnear : a0 S * d1 x x' ≤ vectorBlockSpacing S x
  · exact h.norm_Ad_hol_sub_le_of_near hβ hβ₁ hγ hx hx' hd hnear hT
  · exact norm_Ad_hol_sub_le_of_far hU₀ hβ₁ (h.sq_mul_norm_le hx i) (h.sq_mul_norm_le hx' i)
      hd (hx.trans (mul_le_mul_of_nonneg_left (not_le.1 hnear).le (by positivity)))

/-- **The local Hölder norm at a neighbouring background** (`S-lem:holder-landau`, the proof, the
bound of `‖K‖_{β,(-2),1}`): if `f` has the bound `α` with the transports of `W = e^{ia₀A}U₀`, where
`a(x)‖A(x)‖ ≤ α₂` and `32 L α₂ ≤ 1`, then its norm `‖f‖_{β,(-2),1}` (`C-eq:local-holder-norm`) with
the transports of `U₀` is at most `3L³α`. -/
theorem landauLocalHolderNorm_le [NeZero N] {ι : Type} [Finite ι] [Nonempty ι] {f : ι → Fine → Mat}
    {U₀ : Config N (SequenceAverages.N0 S)} {A : Form1 N (SequenceAverages.N0 S)} {α₂ : ℝ}
    (h : LayerHolderBound S (AverageHolo.moveC U₀ (aC S • A)) f β α)
    (hU₀ : LatticeKappa.IsGField G U₀) (hRM : 3 * S.L ≤ S.R * S.L ^ S.mM) (hβ : 0 ≤ β)
    (hβ₁ : β ≤ 1) (hA : ∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ α₂)
    (hα₂ : 32 * S.L * α₂ ≤ 1) :
    landauLocalHolderNorm U₀ (fun _ ↦ 1) β (-2) f ≤ 3 * S.L ^ 3 * α := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hα := h.nonneg (Classical.arbitrary ι)
  have ha (y : Bp S) := vectorBlockSpacing_pos S y.1
  have hnear {x : Fine} {y : Bp S} (hx : dinf x y.1 < S.L ^ S.toDomSeq.sc y.1) :
      vectorBlockSpacing S y.1 ≤ S.L * vectorBlockSpacing S x :=
    vectorBlockSpacing_le_mul (by omega) (by rw [dinf_comm]; exact hx.le)
  refine retained_local_holder_norm_le U₀ _ (fun _ ↦ zero_le_one) β _ f
    (fun y ↦ S.L ^ 2 * α / vectorBlockSpacing S y.1 ^ 2)
    (fun y ↦ 2 * S.L ^ 3 * α / vectorBlockSpacing S y.1 ^ 2) _
    (fun y ↦ by positivity) (fun y ↦ by positivity) ?_ ?_ ?_
  · intro y i x hx
    rw [le_div_iff₀ (pow_pos (ha y) 2), mul_comm]
    exact h.sq_mul_norm_le (hnear hx) i
  · intro y i x x' γ hx hx' _ hd hγ
    have hdist : a0 S * d1 x x' / vectorBlockSpacing S y.1 = d1 x x' / aB S y :=
      mul_div_mul_left _ _ (a0_pos S).ne'
    have hd' : (d1 x x' : ℝ) ≤ aB S y := by rw [aB]; exact_mod_cast hd
    have hT := norm_Ad_hol_moveC_sub_le hU₀ hRM hA hα₂ hγ hx.le hd (f i x')
    have hb := h.norm_Ad_hol_sub_le hU₀ hβ hβ₁ hγ (hnear hx) (hnear hx')
      (mul_le_mul_of_nonneg_left hd' (a0_pos S).le) (by rw [hdist]; exact hT)
    rw [hdist] at hb
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos (ha y) 2)]
    linarith only [hb]
  · intro y
    have hpow : (a0 S * aB S y) ^ (-(-2 : ℝ)) = vectorBlockSpacing S y.1 ^ 2 := by
      rw [neg_neg]
      exact Real.rpow_natCast _ 2
    have hL₃ : (S.L : ℝ) ^ 2 * α ≤ S.L ^ 3 * α :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by norm_num)) hα
    rw [hpow, one_mul, ← add_div, mul_div_cancel₀ _ (pow_pos (ha y) 2).ne']
    linarith only [hL₃]

end LayerHolderBound

/-! ### The Hölder bound of the curvature -/

/-- **`W` has the Hölder bound `α` of the exponent `β`** (`S-eq:holder-curvature`): for every site
`x` and all directions, `a(x)² ‖F(W)(p)‖ ≤ α` for the plaquette `p` with the first corner `x`, and
`a(x)² ‖Ad_{W(γ)} F(W)(p') - F(W)(p)‖ ≤ α (|x - x'|₁ / a(x))^β` for the parallel plaquettes `p'`
with the first corner `x'` within `a(x)` and the shortest paths `γ` from `x` to `x'`. -/
abbrev HolderCurvature (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (W : Config N (SequenceAverages.N0 S)) (β α : ℝ) : Prop :=
  LayerHolderBound S W (fun i : Fin 4 × Fin 4 ↦ curv (aC S) hG W i.1 i.2) β α

namespace HolderCurvature

variable {W U₀ : Config N (SequenceAverages.N0 S)} {β α : ℝ}

/-- **The Hölder bound of the curvature is gauge invariant** (the remark after
`S-eq:holder-curvature`), by `F(W^u) = Ad_u F(W)` (`C-eq:current-covariance`). -/
theorem gauge (h : HolderCurvature S hG W β α) {u : Fine → GLN} (hu : ∀ x, u x ∈ G.carrier) :
    HolderCurvature S hG (W.gauge u) β α := by
  unfold HolderCurvature
  rw [curv_gauge_of_mem_carrier (aC S) hG W hu]
  exact LayerHolderBound.gauge h hu

/-- **The Hölder bound of the curvature passes to the truncated sequences** (the remark after
`S-eq:holder-curvature`), whose spacing at a site is `a_{min(j(x), m)}`. -/
theorem truncate (h : HolderCurvature S hG W β α) (hβ : 0 ≤ β) (m : ℕ) :
    HolderCurvature (S.truncate m) hG W β α :=
  LayerHolderBound.truncate h hβ m

/-- **The Hölder norm of the curvature of `W = e^{ia₀A}U₀` at the background `U₀`**
(`S-lem:holder-landau`, the proof): `‖F(W)‖_{β,(-2),1} ≤ 3L³α`, with the transports of `U₀`, if `W`
has the Hölder bound `α`, `a(x)‖A(x)‖ ≤ α₂` and `32 L α₂ ≤ 1`.  The source has `7L⁴α₀` for
`F(W) - F(U₀)`. -/
theorem landauLocalHolderNorm_le [NeZero N] {A : Form1 N (SequenceAverages.N0 S)} {α₂ : ℝ}
    (h : HolderCurvature S hG (AverageHolo.moveC U₀ (aC S • A)) β α)
    (hU₀ : LatticeKappa.IsGField G U₀) (hRM : 3 * S.L ≤ S.R * S.L ^ S.mM) (hβ : 0 ≤ β)
    (hβ₁ : β ≤ 1) (hA : ∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ α₂)
    (hα₂ : 32 * S.L * α₂ ≤ 1) :
    landauLocalHolderNorm U₀ (fun _ ↦ 1) β (-2) (fun i : Fin 4 × Fin 4 ↦
      curv (aC S) hG (AverageHolo.moveC U₀ (aC S • A)) i.1 i.2) ≤ 3 * S.L ^ 3 * α :=
  LayerHolderBound.landauLocalHolderNorm_le h hU₀ hRM hβ hβ₁ hA hα₂

end HolderCurvature

/-! ### The bound of the plaquettes -/

/-- **`U` has its values in `G` and satisfies the first bound of `C-eq:plaquette-regular`**:
`|U(∂p) - 1| ≤ α (a₀ / a_j)²` for the plaquettes `p` of `Ω_j`.  It is `RetainedGauge.RegularField`
without the bound of the current. -/
def PlaquetteRegular (S : SeqDom) (G : GaugeGroup N) (U : Config N (SequenceAverages.N0 S))
    (α : ℝ) : Prop :=
  LatticeKappa.IsGField G U ∧ ∀ j ≤ S.k, ∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x →
    hs ((plaq U μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j) ^ 2

/-- The fields of `𝔘(α)` satisfy the bound of the plaquettes. -/
theorem _root_.CoreLean.RetainedGauge.RegularField.plaquetteRegular
    {U : Config N (SequenceAverages.N0 S)} {α : ℝ} (h : RetainedGauge.RegularField S hG U α) :
    PlaquetteRegular S G U α :=
  ⟨h.1, fun j hj ↦ (h.2 j hj).1⟩

namespace PlaquetteRegular

variable {U : Config N (SequenceAverages.N0 S)} {α α' : ℝ}

/-- The bound weakens as the constant grows. -/
theorem mono (h : PlaquetteRegular S G U α) (hα : α ≤ α') : PlaquetteRegular S G U α' :=
  ⟨h.1, fun j hj μ ν x hμν hx ↦ (h.2 j hj μ ν x hμν hx).trans (by gcongr)⟩

/-- The bound is invariant under gauge transformations with values in `G`. -/
theorem gauge (h : PlaquetteRegular S G U α) {u : Fine → GLN} (hu : ∀ x, u x ∈ G.carrier) :
    PlaquetteRegular S G (U.gauge u) α :=
  ⟨fun μ x ↦ G.carrier.mul_mem (G.carrier.mul_mem (hu x) (h.1 μ x)) (G.carrier.inv_mem (hu _)),
    fun j hj μ ν x hμν hx ↦ by
      rw [hs_plaq_gauge_sub_one (hu x)]
      exact h.2 j hj μ ν x hμν hx⟩

/-- The bound passes to the truncated sequences, whose domains are smaller. -/
theorem truncate (h : PlaquetteRegular S G U α) (m : ℕ) : PlaquetteRegular (S.truncate m) G U α :=
  ⟨h.1, fun j hj μ ν x hμν hx ↦ h.2 j hj μ ν x hμν <| by
    have hs : (S.truncate m).Ω j ⊆ S.Ω j := RetainedInteriorAveragesTruncation.trunc_subset S m j
    exact ⟨hs hx.1, hs hx.2.1, hs hx.2.2.1, hs hx.2.2.2⟩⟩

/-- The bound of the plaquettes in the operator norm (`C-lem:norms`(i)). -/
theorem plaqBound (h : PlaquetteRegular S G U α) {j : ℕ} (hj : j ≤ S.k) :
    PlaqBound U (S.toDomSeq.Ω j) (√N * α * (a0 S / sp S.L S.k j) ^ 2) := fun μ ν x hμν hx ↦ by
  rw [mul_assoc]
  exact (opNorm_le_sqrt_mul_hs _).trans
    (mul_le_mul_of_nonneg_left (h.2 j hj μ ν x hμν hx) (Real.sqrt_nonneg _))

end PlaquetteRegular

end CoreLean.WilsonLoop
