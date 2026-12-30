module

public import CoreLean.RetainedSolutionHolder
public import CoreLean.WilsonLoop.Core.CellsOn
public import CoreLean.WilsonLoop.Core.PlaquetteComparison
public import CoreLean.WilsonLoop.Core.ReferenceFieldLemmas

/-!
# The modulus of the first differences of a field from its comparison bound

Core (`BALABAN_CORE.tex`), `prop:third-inside`, the last statement: the first differences of the three
fields are Hölder continuous at the scale of the layer, with the right sides of
`eq:third-inside-bounds` as constants.

The Core integrates the third line of `eq:background-derivative`.  Here the modulus is read off the
bound itself, `comparisonFieldSize`, which contains the Laplacian: over a base which in a cube of the
side `8a_j` around the site is a gauge transform of `e^{ia₀A}` with a small `A`, `prop:interior-schauder`
bounds the modulus of the first differences by the field, its first differences, and its Laplacian.

## Main definitions

* `HasSmallGauge`: the condition on the base.

## Main statements

* `HasSmallGauge.of_spacingMove`: a gauge transform of `e^{ia₀A}` with a small `A` satisfies it.
* `HasSmallGauge.sq_mul_gradIncrement_le`: `a_j² ‖Ad_{U(γ)}(∇H)(z) - (∇H)(x)‖ ≤ C_I(β) s (|x-z|₁/L^j)^β`
  where the left side of `eq:comparison` is at most `s` in the cube.

## Implementation notes

* The exponent is `0 < β < 1`, and the constant is that of `prop:interior-schauder`.
* `HasSmallGauge` is `RetainedVariational.RetainedSolutionLocalGauge` on our lattices.

## References

* Core `prop:third-inside`, `prop:interior-schauder`, `eq:comparison`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom RetainedVariational Transports WalkLocal

variable {N : ℕ}

/-- **A configuration is in a cube a transform of `e^{ia₀A}` with a small field** (Core,
`prop:interior-schauder`, the condition on the configuration): in the cube of the sites within `4K` of
`x` there are a gauge transformation `u` with values in `G` and a form `A` with values in `𝔤ᶜ` with
`V^u = e^{ia₀A}`, and with `a‖A‖` and `a²‖∂A‖`, `a = Ka₀`, at most the number of upstream's gauges. -/
def HasSmallGauge {n : ℕ} [NeZero n] (G : GaugeGroup N) (a₀ : ℝ) (V : Config N n) (x : Site n)
    (K : ℕ) : Prop :=
  ∃ (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N n), (∀ z, u z ∈ G.carrier) ∧
    (∀ i z, dinf z x ≤ 4 * K → dinf (z + unit _ i) x ≤ 4 * K →
      A i z ∈ G.lieC ∧ K * a₀ * ‖A i z‖ ≤ retainedVectorSchauderGaugeCutoff N ∧
        V.gauge u i z = expU (Complex.I • ((a₀ : ℂ) • A i z))) ∧
    ∀ i j z, dinf z x ≤ 4 * K → dinf (z + unit _ i) x ≤ 4 * K → dinf (z + unit _ j) x ≤ 4 * K →
      dinf (z + unit _ j + unit _ i) x ≤ 4 * K →
        (K * a₀) ^ 2 * ‖Dfw (a₀ : ℂ) RelativeAverage.oneC j (A i) z‖ ≤
          retainedVectorSchauderGaugeCutoff N

/-- **The modulus of the first differences of a matrix function** (Core, `prop:interior-schauder`, without
the divergence part), on a lattice of the size of upstream's. -/
theorem HasSmallGauge.norm_Ad_Dfw_sub_le [NeZero N] {n : ℕ} [NeZero n] {G : GaugeGroup N} {a₀ : ℝ}
    (S : SeqDom) (hn : n = SequenceAverages.N0 S) (ha₀ : a₀ = SequenceAverages.a0 S)
    {V : Config N n} {x : Site n} {K : ℕ} (hV : HasSmallGauge G a₀ V x K) (hK : 1 ≤ K)
    (hroom : 16 * K ≤ n) {β T : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hT : 0 ≤ T)
    {v : Site n → Matrix (Fin N) (Fin N) ℂ} (hv : ∀ z, dinf z x ≤ 4 * K → ‖v z‖ ≤ T * (K * a₀))
    (hdv : ∀ i z, dinf z x ≤ 4 * K → ‖Dfw (a₀ : ℂ) V i v z‖ ≤ T)
    (hlap : ∀ z, dinf z x ≤ 4 * K → ‖Lap (a₀ : ℂ) V v z‖ ≤ T / (K * a₀)) {z : Site n}
    {γ : List (Bond n)} (hd : d1 x z ≤ K) (hγ : IsShortest x z γ) (ν : Fin 4) :
    ‖Ad (V.hol γ) (Dfw (a₀ : ℂ) V ν v z) - Dfw (a₀ : ℂ) V ν v x‖ ≤
      InteriorSchauder.CI β * T * ((d1 x z : ℝ) / K) ^ β := by
  subst hn ha₀
  have h := retained_solution_interior_of_gauge V x hK hroom hV hβ hβ₁ hT (fun _ ↦ 0) v
    (Lap (SequenceAverages.a0 S : ℂ) V v) (fun _ _ ↦ 0) (fun z _ ↦ ?_) hv (fun i z hz _ ↦ hdv i z hz)
    (fun z hz ↦ hlap z ?_) (fun _ _ _ ↦ by rw [norm_zero]) (fun _ _ _ _ _ _ _ _ ↦ ?_) z γ hd hγ ν
  · simpa only [Finset.sum_const_zero, add_zero] using h
  · simp [Dbw, Ad]
  · have : 2 * dinf z x ≤ 5 * K := hz
    omega
  · simp [Ad]

/-- **A gauge transform of `e^{ia₀A}` has a small gauge** (Core, `prop:third-inside`: "the
configurations `c₁^r` and `U_{h,1/2}` are their transforms of configurations `e^{ia₀𝓕}` with fields
`𝓕` which are small in the unit `a_h`"): if `U = (e^{ia₀A})^w` on the bonds of the cube, with `w` with
values in `G` and `a‖A‖ + a²‖∂A‖` at most the number of upstream's gauges there. -/
theorem HasSmallGauge.of_spacingMove {S : Scales} {G : GaugeGroup N} {U : GField G S.size}
    {x : Site S.size} {K : ℕ} {A : Form1 N S.size} (hA : ∀ μ z, A μ z ∈ G.lie)
    {w : Site S.size → G.carrier}
    (hU : ∀ i z, dinf z x ≤ 4 * K → dinf (z + unit _ i) x ≤ 4 * K →
      U i z = (1 : GField G S.size).spacingMove hA w i z)
    (hsize : ∀ z, dinf z x ≤ 4 * K → comparisonFieldSize (1 : GField G S.size) A (K * S.spacing 0) z ≤
      retainedVectorSchauderGaugeCutoff N) : HasSmallGauge G (S.spacing 0) U.toConfig x K := by
  have ha : 0 ≤ (K : ℝ) * S.spacing 0 := by have := S.spacing_pos 0; positivity
  refine ⟨fun z ↦ ((w z)⁻¹ : G.carrier), A, fun z ↦ ((w z)⁻¹).2, fun i z hz hz' ↦ ⟨?_, ?_, ?_⟩,
    fun i j z hz _ _ _ ↦ ?_⟩
  · exact GaugeGroup.lie_subset_lieC (hA i z)
  · exact (mul_norm_le_comparisonFieldSize _ A ha z i).trans (hsize z hz)
  · have h : (U i z : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
        w z * (expU (Complex.I • ((S.spacing 0 : ℂ) • A i z)) * 1) *
          (w (z + unit _ i) : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ :=
      congrArg Subtype.val (hU i z hz hz')
    change ((w z : (Matrix (Fin N) (Fin N) ℂ)ˣ))⁻¹ * (U i z : (Matrix (Fin N) (Fin N) ℂ)ˣ) *
      ((w (z + unit _ i) : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹)⁻¹ = _
    rw [h, mul_one, inv_inv, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
  · exact (sq_mul_norm_Dfw_le_comparisonFieldSize (1 : GField G S.size) A ha z j i).trans
      (hsize z hz)

/-- **The modulus of the first differences from the bound of the comparison** (Core,
`prop:third-inside`, "the first differences of the three fields are Hölder continuous at the scale of the
layer"): if the base has a small gauge in the cube of the sites within `4L^j` of `x`, and the left side
of `eq:comparison` in the unit `a_j` is at most `s` there, then
`a_j² ‖Ad_{U(γ)}(∇_U H)(z) - (∇_U H)(x)‖ ≤ C_I(β) s (|x - z|₁/L^j)^β` for every shortest path `γ` of a
length of at most `L^j`, `0 < β < 1`. -/
theorem HasSmallGauge.sq_mul_gradIncrement_le [NeZero N] {S : Scales} {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} [NeZero R]
    (D : DomainSeq S e he R) {G : GaugeGroup N} {U : GField G S.size} {x : Site S.size} {j : ℕ}
    (hU : HasSmallGauge G (S.spacing 0) U.toConfig x (S.L ^ j)) (hroom : 16 * S.L ^ j ≤ S.size)
    {β s : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) {H : Form1 N S.size}
    (hH : ∀ z, dinf z x ≤ 4 * S.L ^ j → comparisonFieldSize U H (S.spacing j) z ≤ s)
    {z : Site S.size} {γ : List (Bond S.size)} (hd : d1 x z ≤ S.L ^ j) (hγ : IsShortest x z γ) :
    S.spacing j ^ 2 * gradIncrement U.toConfig H x z γ ≤
      InteriorSchauder.CI β * s * ((d1 x z : ℝ) / S.L ^ j) ^ β := by
  have ha := S.spacing_pos j
  have haK : ((S.L ^ j : ℕ) : ℝ) * S.spacing 0 = S.spacing j := by
    rw [S.spacing_eq_pow_mul j, Nat.cast_pow]
  have hs : 0 ≤ s := (comparisonFieldSize_nonneg U H ha.le x).trans (hH x (by simp))
  have hT : 0 ≤ s / S.spacing j ^ 2 := by positivity
  rw [gradIncrement, ← le_div_iff₀' (pow_pos ha 2)]
  have hr : 0 ≤ InteriorSchauder.CI β := InteriorSchauder.CI_nonneg hβ hβ₁
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have h := hU.norm_Ad_Dfw_sub_le D.toSeqDom D.size_eq_N0 D.a0_toSeqDom.symm
    (Nat.one_le_pow _ _ S.L_pos) hroom hβ hβ₁ hT (v := H i.2) (fun z hz ↦ ?_) (fun κ z hz ↦ ?_)
    (fun z hz ↦ ?_) hd hγ i.1
  · refine h.trans_eq ?_
    rw [Nat.cast_pow]
    ring
  · rw [haK, div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha 2)]
    have := mul_le_mul_of_nonneg_right ((mul_norm_le_comparisonFieldSize U H ha.le z i.2).trans
      (hH z hz)) ha.le
    linarith only [this]
  · rw [le_div_iff₀' (pow_pos ha 2)]
    exact (sq_mul_norm_Dfw_le_comparisonFieldSize U H ha.le z κ i.2).trans (hH z hz)
  · rw [haK, div_div, ← pow_succ, le_div_iff₀' (pow_pos ha 3)]
    refine le_trans ?_ (hH z hz)
    have h₁ := norm_le_pi_norm (fun k ↦ Lap (S.spacing 0 : ℂ) U.toConfig (H k) z) i.2
    have h₂ := mul_le_mul_of_nonneg_left h₁ (pow_pos ha 3).le
    refine h₂.trans ?_
    rw [comparisonFieldSize]
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_left (by positivity))

end CoreLean.WilsonLoop

end
