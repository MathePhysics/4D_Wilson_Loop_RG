import CoreLean.RetainedUnitLatticeIIFinal
import CoreLean.WalkSmall
import CoreLean.RetainedRegularTerms

/-! # The statements of `thm:unit-lattice`(iii)–(v), `lem:layer-pair`(vi) and their §11 inputs

BALABAN_CORE.tex (`2c432bb53cdf`). The statements are written first, as `Prop` definitions, each checked line by line
against the core (`SECTION10_PLAN.md`, the plan of 6 Dec 2026, 15:58); the proofs follow in separate modules.

The objects:
* `SmallWith`: the configuration `e^{ia₀A''}U₀` is small on the bonds of `Q` with the numbers `(α, α₁)`
  (`def:walk-cubes`(iv), with `U₀` and `A''` given, so that holomorphy in `A''` at a fixed gauge field can be stated);
* `blockN`: the block `Bⁿ(y)` of order `n` of a site `y` of `T^{(n)}`, as a set of sites of `T^{(0)}`;
* `UnitLocalFieldStatement`: `lem:unit-local-field`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SequenceAverages MultiscaleAverages RetainedGauge WalkLocal AverageHolo

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The configuration `e^{ia₀A''}U₀` is small on the bonds of `Q`** with the numbers `(α, α₁)` at the scale `j`
(`def:walk-cubes`(iv), `eq:cube-setting`; units `a₀ = 1`, `a_j = L^j`): there are a gauge transformation `v` with
values in `G` and a form `A` with values in `𝔤` with `U₀^v = e^{iA}` on the bonds of `Q`, and the bounds of
`eq:cube-setting` hold at every site `x` of `Q`, the value and the difference at `x` being formed with bonds of `Q`:
`a_j‖A(x)‖ + a_j²‖(∇A)(x)‖ ≤ α` and `a_j‖A''(x)‖ + a_j²‖(∇_{U₀}A'')(x)‖ ≤ α₁`, in the form "for every value and every
difference at `x` which are formed in `Q`, their weighted sum is at most the number", and for a value alone. -/
def SmallWith (G : GaugeGroup N) (S : SeqDom) (j : ℕ) (Q : Set (Site (SequenceAverages.N0 S)))
    (U0 : Config N (SequenceAverages.N0 S)) (A'' : Form1 N (SequenceAverages.N0 S)) (α α₁ : ℝ) : Prop :=
  ∃ (A : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (v : Site (SequenceAverages.N0 S) → GLN),
    (∀ x, v x ∈ G.carrier) ∧ (∀ μ x, A μ x ∈ G.lie) ∧ (∀ μ x, A'' μ x ∈ G.lieC) ∧
    (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U0.gauge v μ x = expU (Complex.I • A μ x)) ∧
    (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q →
      (S.L : ℝ) ^ j * ‖A μ x‖ ≤ α ∧ (S.L : ℝ) ^ j * ‖A'' μ x‖ ≤ α₁) ∧
    (∀ μ μ' ν x, x ∈ Q → x + unit _ μ ∈ Q → x + unit _ ν ∈ Q → x + unit _ μ' ∈ Q →
      x + unit _ μ' + unit _ ν ∈ Q →
      (S.L : ℝ) ^ j * ‖A μ x‖ + ((S.L : ℝ) ^ j) ^ 2 * ‖A ν (x + unit _ μ') - A ν x‖ ≤ α ∧
      (S.L : ℝ) ^ j * ‖A'' μ x‖ + ((S.L : ℝ) ^ j) ^ 2 * ‖Ad (U0 μ' x) (A'' ν (x + unit _ μ')) - A'' ν x‖ ≤ α₁)

/-- **The block `Bⁿ(y)`** of order `n` of a site `y` of `T^{(n)}`: the sites of `T^{(0)}` in the closed cube of side
`a_n` about `y`. -/
def blockN (S : SeqDom) (n : ℕ) (y : Site (nn (hS S) S.mT S.k n)) : Set (Site (SequenceAverages.N0 S)) :=
  {x | dist (S.ef x) (levelPoint S n y) ≤ sp S.L S.k n / 2}

/-- **`lem:unit-local-field`** (core l. 10556): there are `c_av > 0` and `C_av` such that for a configuration
`𝐔 = e^{ia₀A''}U₀` small on `□̃⁹` (a cube of side `20Ma_n` about `c`) with numbers `α + α₁ < c_av`, at the bonds `c'`
of `T^{(n)}` whose blocks of order `n` lie in `□̃⁹`, `Mⁿ(𝐔)(c') = e^{iX(c')}V(c')`, `V = Mⁿ(U₀)`, with
`X(c') ∈ 𝔤^c`, `‖X(c')‖ ≤ C_avα₁`, `X(c')` holomorphic in `A''` for the fixed gauge field `U₀`; and
`|V(∂p) − 1| ≤ 20α` for the plaquettes `p` of `T^{(n)}` the blocks of whose corners lie in `□̃⁹`. -/
def UnitLocalFieldStatement (G : GaugeGroup N) : Prop :=
  ∀ L₀ : ℕ, 28 ≤ L₀ → ∃ (cav Cav : ℝ), 0 < cav ∧ 0 ≤ Cav ∧
  ∀ (S : SeqDom) (n : ℕ), S.L = L₀ → n ≤ S.k → ∀ (c : Tor (ellT S.L S.mT)) (U0 : Config N (SequenceAverages.N0 S)),
    LatticeKappa.IsGField G U0 →
  ∃ X : Form1 N (SequenceAverages.N0 S) → Fin 4 → Site (nn (hS S) S.mT S.k n) → Mat,
  ∀ (A'' : Form1 N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ < cav →
    SmallWith G S n (tcube S n c 9) U0 A'' α α₁ →
    (∀ μ y, blockN S n y ⊆ tcube S n c 9 → blockN S n (y + unit _ μ) ⊆ tcube S n c 9 →
      Vq (hS S) S.mT S.k (moveC U0 A'') n μ y = expU (Complex.I • X A'' μ y) * Vq (hS S) S.mT S.k U0 n μ y ∧
      X A'' μ y ∈ G.lieC ∧ ‖X A'' μ y‖ ≤ Cav * α₁ ∧ AnalyticAt ℂ (fun B => X B μ y) A'') ∧
    (∀ μ ν y, blockN S n y ⊆ tcube S n c 9 → blockN S n (y + unit _ μ) ⊆ tcube S n c 9 →
      blockN S n (y + unit _ ν) ⊆ tcube S n c 9 → blockN S n (y + unit _ μ + unit _ ν) ⊆ tcube S n c 9 →
      hs (((plaq (Vq (hS S) S.mT S.k U0 n) μ ν y : GLN) : Mat) - 1) ≤ 20 * α)

/-- **The box `Δ'_c`** of a bond `c` of `T^{(n+1)}` with `c₋ = y`, in the units of `T^{(n)}`: the union of the blocks
`B¹(z)`, `|z − c₋|_∞ ≤ a_{n+1}`, the sites with offsets at most `L + h = 3h + 1` from `y`. -/
def DeltaP {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) : Set (Site n) := {z | Blocks.dinf z y ≤ 3 * h + 1}

/-- **`lem:unit-maps`** (core l. 10568), for every half block size `h` and radius `r_M` of the coordinate setting:
there are `c_um > 0` and `C_um` such that, at a bond `c = (y, y + Le_μ)` of `T^{(n+1)}`, for `𝐕 = e^{iX}V` with
`V` a gauge field whose plaquettes with corners in `Δ'_c` are at most `α`, `X` with values in `𝔤^c` and
`‖X‖_∞ ≤ ξ` on the bonds of `Δ'_c`, `α + ξ ≤ c_um`:
(i) for `‖B‖_c < c_um`, `Lq_c` is invertible with `‖(Lq_c)⁻¹‖ ≤ 2L³`, `‖L(Q̃B)(c)‖ ≤ C_um‖B‖_c`,
`‖C̃^{(2)}(B)(c)‖ ≤ C_um‖B‖_c²`, `C̃(·)(c)` vanishes to the second order at `0`, and `Q̃B` and `C̃(B)(c)` are
holomorphic in `(X, B)`;
(ii) for `y' ∈ {c₋, c₊}`, `x ∈ B¹(y')` and `‖B‖_c < c_um`, `B̃(y', x)B` depends on `B` on the bonds of `B¹(y')` only,
is holomorphic in `X`, and `‖B̃(y', x)B‖ ≤ C_um‖B‖_c`;
(iii) the bounds `eq:unit-remainder` at `𝐕` for `‖B‖_c, ‖B'‖_c ≤ r₀/4`, and for `‖B‖_c ≤ a₇` the equation
`z = C̃(B − δ_c(Lq_c)⁻¹z)(c)` has exactly one solution `D̃(B)(c)` with `‖D̃(B)(c)‖ ≤ a₇`, holomorphic in `(X, B)`,
with `‖D̃(B)(c)‖ ≤ C_ul‖B‖_c²` and the part of the second order `C̃^{(2)}(B)(c)`;
(iv) under a complex gauge transformation `w` of the sites of `Δ'_c` for which `𝐕^w` is also of the form of the
hypothesis, `Q̃`, `C̃` and `B̃` at `𝐕^w`, applied to `B^w = Ad_wB`, are those at `𝐕` conjugated by `Ad_{w(c₋)}`, resp.
`Ad_{w(y')}`; at `X = 0` and for `B` with values in `𝔤` they have values in `𝔤`. -/
def UnitMapsStatement (G : GaugeGroup N) : Prop :=
  ∀ (h : ℕ) (rM : ℝ), 28 ≤ 2 * h + 1 → 0 < rM →
  ∃ (cum Cum : ℝ), 0 < cum ∧ 0 ≤ Cum ∧
  ∀ (n : ℕ) [NeZero n], 8 * h + 8 ≤ n → ∀ (y : Site n) (μ : Fin 4) (V : Config N n) (X : Form1 N n) (α ξ : ℝ),
    LatticeKappa.IsGField G V →
    (∀ μ' ν' z, z ∈ DeltaP y h → z + unit n μ' ∈ DeltaP y h → z + unit n ν' ∈ DeltaP y h →
      z + unit n μ' + unit n ν' ∈ DeltaP y h → hs (((plaq V μ' ν' z : GLN) : Mat) - 1) ≤ α) →
    (∀ ν z, z ∈ DeltaP y h → z + unit n ν ∈ DeltaP y h → X ν z ∈ G.lieC ∧ ‖X ν z‖ ≤ ξ) →
    0 ≤ α → 0 ≤ ξ → α + ξ ≤ cum →
    let Vb := moveC V X
    -- (i)
    (IsUnit (((2 * h + 1 : ℕ) : ℂ) • qc Vb y μ h) ∧
      ‖Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • qc Vb y μ h)‖ ≤ 2 * Lr h ^ 3) ∧
    (∀ B : Form1 N n, normC y h μ B < cum →
      ‖((2 * h + 1 : ℕ) : ℂ) • Qt Vb y μ h B‖ ≤ Cum * normC y h μ B ∧
      ‖Ct2 Vb B y μ h‖ ≤ Cum * normC y h μ B ^ 2 ∧
      AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => Qt (moveC V p.1) y μ h p.2) (X, B) ∧
      AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => Ct (moveC V p.1) p.2 y μ h) (X, B)) ∧
    Ct Vb 0 y μ h = 0 ∧ fderiv ℂ (fun B => Ct Vb B y μ h) 0 = 0 ∧
    -- (ii)
    (∀ (y' : Site n), (y' = y ∨ y' = LatticePaths.ofs y (Pi.single μ ((2 * h + 1 : ℕ) : ℤ))) →
      ∀ (x : BlockPaths.Pts h) (B : Form1 N n), normC y h μ B < cum →
        Btil Vb y' h x B = Btil Vb y' h x (restP (AxialReference.Bm y' h) B) ∧
        AnalyticAt ℂ (fun X' : Form1 N n => Btil (moveC V X') y' h x B) X ∧
        ‖Btil Vb y' h x B‖ ≤ Cum * normC y h μ B) ∧
    -- (iii)
    (∀ B B' : Form1 N n, normC y h μ B ≤ r0 h rM / 4 → normC y h μ B' ≤ r0 h rM / 4 →
      ‖Ct Vb B y μ h‖ ≤ 4 * normC y h μ B ^ 2 / r0 h rM ^ 2 ∧
      ‖Ct Vb B y μ h - Ct Vb B' y μ h‖ ≤
        16 / r0 h rM ^ 2 * max (normC y h μ B) (normC y h μ B') * normC y h μ (B - B')) ∧
    (∀ B : Form1 N n, normC y h μ B ≤ a7 h rM →
      ‖Dt Vb y μ h (a7 h rM) B‖ ≤ a7 h rM ∧
      Ct Vb (B - iotaC Vb y μ h (Dt Vb y μ h (a7 h rM) B)) y μ h = Dt Vb y μ h (a7 h rM) B ∧
      (∀ z : Mat, ‖z‖ ≤ a7 h rM → Ct Vb (B - iotaC Vb y μ h z) y μ h = z → z = Dt Vb y μ h (a7 h rM) B) ∧
      ‖Dt Vb y μ h (a7 h rM) B‖ ≤ Cul h rM * normC y h μ B ^ 2 ∧
      secondPart (Dt Vb y μ h (a7 h rM)) B = Ct2 Vb B y μ h) ∧
    (∀ B : Form1 N n, normC y h μ B < a7 h rM →
      AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => Dt (moveC V p.1) y μ h (a7 h rM) p.2) (X, B)) ∧
    -- (iv)
    (∀ (w : Site n → GLN) (V' : Config N n) (X' : Form1 N n) (α' ξ' : ℝ), LatticeKappa.IsGField G V' →
      (∀ μ' ν' z, z ∈ DeltaP y h → z + unit n μ' ∈ DeltaP y h → z + unit n ν' ∈ DeltaP y h →
        z + unit n μ' + unit n ν' ∈ DeltaP y h → hs (((plaq V' μ' ν' z : GLN) : Mat) - 1) ≤ α') →
      (∀ ν z, z ∈ DeltaP y h → z + unit n ν ∈ DeltaP y h → X' ν z ∈ G.lieC ∧ ‖X' ν z‖ ≤ ξ') →
      0 ≤ α' → 0 ≤ ξ' → α' + ξ' ≤ cum →
      (∀ ν z, z ∈ DeltaP y h → z + unit n ν ∈ DeltaP y h → (Vb.gauge w) ν z = moveC V' X' ν z) →
      ∀ B : Form1 N n, normC y h μ B < cum →
        Qt (moveC V' X') y μ h (RelativeAverage.AdF w B) = Ad (w y) (Qt Vb y μ h B) ∧
        Ct (moveC V' X') (RelativeAverage.AdF w B) y μ h = Ad (w y) (Ct Vb B y μ h) ∧
        ∀ (y' : Site n), (y' = y ∨ y' = LatticePaths.ofs y (Pi.single μ ((2 * h + 1 : ℕ) : ℤ))) →
          ∀ x : BlockPaths.Pts h,
            Btil (moveC V' X') y' h x (RelativeAverage.AdF w B) = Ad (w y') (Btil Vb y' h x B)) ∧
    (∀ B : Form1 N n, normC y h μ B < cum → (∀ ν z, B ν z ∈ G.lie) → X = 0 →
      Qt V y μ h B ∈ G.lie ∧ Ct V B y μ h ∈ G.lie ∧
      ∀ (y' : Site n), (y' = y ∨ y' = LatticePaths.ofs y (Pi.single μ ((2 * h + 1 : ℕ) : ℤ))) →
        ∀ x : BlockPaths.Pts h, Btil V y' h x B ∈ G.lie)

section Pairs

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

open Classical in
/-- **`𝖻^*(Λ)` read from the step**: the bonds of `𝖻^*(𝒪) = 𝖻(𝒪) \ {b₀(c) | c ∈ 𝖼(𝒪)}` with both ends in `Λ`
(`bStarO`); it equals `bStarL` of every coordinate setting of the step (`cset = 𝖼(𝒪)`, `bset = 𝖻(𝒪)`), and does not
depend on the setting. -/
def bStarOL (S : SeqDom) (n : ℕ) (Λ : Set (Tor (ellT S.L S.mT))) : Finset (Fin 4 × Site (nn (hS S) S.mT S.k n)) :=
  Finset.univ.filter fun b => b ∈ bStarO S n ∧ levelPoint S n b.2 ∈ Λ ∧ levelPoint S n (b.2 + unit _ b.1) ∈ Λ

/-- The coordinates of the functions on `𝖻^*(Λ)`, read from the step. -/
abbrev IdxO (S : SeqDom) (n : ℕ) (Λ : Set (Tor (ellT S.L S.mT))) :=
  {b // b ∈ bStarOL S n Λ} × Fin (Module.finrank ℝ (HS hG))

/-- The field of a coordinate, `δ_b(e_a)`. -/
def fldO (S : SeqDom) (n : ℕ) (Λ : Set (Tor (ellT S.L S.mT))) (i : IdxO hG S n Λ) :
    Form1 N (nn (hS S) S.mT S.k n) :=
  deltaB i.1.1 ((hsBasis hG i.2 : ↥(lieSub hG)) : Matrix (Fin N) (Fin N) ℂ)

/-- **The kernel of `C^*Δ^{(n)}C` on `𝖻^*(Λ)`** at a pair `(U, J)` and a coordinate setting `σ` of the step, in the
coordinates of the step (`GamC` with the index set `IdxO`). -/
def GamCO (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Λ : Set (Tor (ellT S.L S.mT))) :
    Matrix (IdxO hG S n Λ) (IdxO hG S n Λ) ℂ := fun i j =>
  (unitBil hG S n ΩD U J σ (σ.Cmap (fldO hG S n Λ i)) (σ.Cmap (fldO hG S n Λ j)) +
    unitBil hG S n ΩD U J σ (σ.Cmap (fldO hG S n Λ j)) (σ.Cmap (fldO hG S n Λ i))) / 2

open Classical in
/-- **`h` at `V^{(n)}`** (`def:unit-average`(ii)), read from `V^{(n)}` and `𝖼(𝒪)`: `(hμ)(b₀(c)) = (Lq_c)⁻¹μ(c)`. -/
def hmapV (S : SeqDom) (n : ℕ) (V : Config N (nn (hS S) S.mT S.k n))
    (D : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Mat) : Form1 N (nn (hS S) S.mT S.k n) :=
  ∑ c ∈ Finset.univ.filter (· ∈ cO S n), deltaB (cb (hS S) S.mT S.k n c)
    (Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) • qc V (cm (hS S) S.mT S.k n c) c.1 (hS S)) (D c))

open Classical in
/-- The restriction of a form to `𝖻^*(𝒪)`. -/
def restrictStarV (S : SeqDom) (n : ℕ) (B : Form1 N (nn (hS S) S.mT S.k n)) : Form1 N (nn (hS S) S.mT S.k n) :=
  fun ν z => if (ν, z) ∈ bStarO S n then B ν z else 0

/-- **`C` at `V^{(n)}`**: `CB = B - hLQ̃B` on `𝖻^*(𝒪)` (`def:unit-form`). -/
def CmapV (S : SeqDom) (n : ℕ) (V : Config N (nn (hS S) S.mT S.k n)) (B : Form1 N (nn (hS S) S.mT S.k n)) :
    Form1 N (nn (hS S) S.mT S.k n) :=
  restrictStarV S n B - hmapV S n V fun c =>
    ((2 * hS S + 1 : ℕ) : ℂ) • Qt V (cm (hS S) S.mT S.k n c) c.1 (hS S) (restrictStarV S n B)

/-- **The bilinear form of the unit lattice at `(𝐔, 𝐉)` with `V^{(n)} = V`**, without a coordinate setting
(`eq:unit-form`; `unitBil` with `h` and `C̃^{(2)}` read from `V`). -/
def unitBilV (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) (V : Config N (nn (hS S) S.mT S.k n))
    (B B' : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  SequenceIndex.pairLB (oldSeq S n) N (embB S n B) (firstOp hG S n ΩD U J (embB S n B')) -
    2 * ConcretePairing.pairForm1 (PairConcrete.aC (oldSeq S n))
      (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U J
        (embB S n (hmapV S n V fun c => Ct2bil V B B' (cm (hS S) S.mT S.k n c) c.1 (hS S)))) J +
    G2bil S n V B B'

/-- **The kernel of `C^*Δ^{(n)}C` on `𝖻^*(Λ)` at `(𝐔, 𝐉)` with `V^{(n)} = V`**, without a coordinate setting; it is
`GamCO` at every setting with `Vref = V`, `cset ↔ 𝖼(𝒪)` and `bset ⊇ 𝖻(𝒪)`. -/
def GamV (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) (V : Config N (nn (hS S) S.mT S.k n))
    (Λ : Set (Tor (ellT S.L S.mT))) : Matrix (IdxO hG S n Λ) (IdxO hG S n Λ) ℂ := fun i j =>
  (unitBilV hG S n ΩD U J V (CmapV S n V (fldO hG S n Λ i)) (CmapV S n V (fldO hG S n Λ j)) +
    unitBilV hG S n ΩD U J V (CmapV S n V (fldO hG S n Λ j)) (CmapV S n V (fldO hG S n Λ i))) / 2

/-- **The domain of `thm:unit-lattice`(iii)** about a pair `(U, J(U))`: the pairs `(A', 𝐉)` of `1`-forms with values in
`𝔤^c` (`def:regular-pairs`(iii), (v)), with `a_j‖A'‖_∞, a_j²‖∇_UA'‖_∞, a_j³‖𝐉 − J(U)‖_∞ < a` on the layers `j` (the
spacing of the layer at the first end; `e^{ia₀A'}U` is `moveC U (a₀A')`, `∇_U` the covariant forward difference over
`a₀`). -/
def PairDomain (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) (a : ℝ) :
    Set (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :=
  {p | (∀ μ x, p.1 μ x ∈ G.lieC ∧ p.2 μ x ∈ G.lieC) ∧ ∀ μ x, WalkLocal.vectorBlockSpacing S x * ‖p.1 μ x‖ < a ∧
      WalkLocal.vectorBlockSpacing S x ^ 3 * ‖p.2 μ x - current (PairConcrete.aC S) hG U μ x‖ < a ∧
      ∀ ν, WalkLocal.vectorBlockSpacing S x ^ 2 *
        ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • (Ad (U ν x) (p.1 μ (x + unit _ ν)) - p.1 μ x)‖ < a}

/-- **The bonds `𝖻(𝒪)` with the bonds of the blocks `B¹(c)`, `c ∈ 𝖼(𝒪)`**, the set `bset` of the coordinate settings at
a complex `V^{(n)}`. With it no bond is fixed (`fset = ∅`), so that a setting exists when `V^{(n)}` is not a gauge field
on the bonds of the blocks outside `𝒪`; the objects of `def:unit-form` (`Cmap`, `hmap`, `C̃^{(2)}`, `𝐆^{(2)}`) on the
fields of `𝖻^*(Λ) ⊆ 𝖻^*(𝒪)` depend on the setting only through `V^{(n)}` and `𝖼(𝒪)`, and are those of the core. -/
def bOext (S : SeqDom) (n : ℕ) : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)) :=
  {b | b ∈ bO S n ∨ ∃ c ∈ cO S n, BondBc (cm (hS S) S.mT S.k n c) (hS S) c.1 b.1 b.2}

open Classical in
/-- **`thm:unit-lattice`(iii), Analyticity** (core l. 7868): in the setting of (ii), there is `a > 0` (with the
constants of (ii)), such that at the pairs `(A', 𝐉)` of `PairDomain` about `(U, J(U))`, with `V^{(n)} = Mⁿ(e^{ia₀A'}U)`,
for every `Λ` the kernel of the form and the covariance (`GamV` and its inverse) are holomorphic functions of
`(A', 𝐉)`, and (ii) holds there. -/
def UnitLatticeIIIStatement : Prop :=
  ∀ (R₀ : SeqDom), 28 ≤ R₀.L →
  ∃ (M₁ R₁ : ℕ) (ϱ γ₀ a κC θ : ℝ), 0 < γ₀ ∧ 0 < a ∧ 0 < κC ∧ 0 < θ ∧
  ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → M₁ ≤ S.L ^ S.mM →
    6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    10 * S.L ^ S.mM < S.L ^ S.mT → S.Ω (n + 2) = ∅ →
  ∀ ΩD : Set (Tor (ellT S.L S.mT)), (oldSeq S n).IsWide ΩD →
    (ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
      C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) ∧
      ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) c) →
    (∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD) →
  ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 < α₀ → RetainedGauge.RegularField S hG U α₀ →
    ((S.L ^ S.mM : ℕ) : ℝ) * α₀ ≤ a →
  ∀ p ∈ PairDomain hG (oldSeq S n) U a,
    ∀ Λ : Set (Tor (ellT S.L S.mT)),
      let Γ := fun q : Form1 N (SequenceAverages.N0 (oldSeq S n)) × Form1 N (SequenceAverages.N0 (oldSeq S n)) =>
        GamV hG S n ΩD (moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) q.2
          (Vq (hS S) S.mT S.k (moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) n) Λ
      (∀ i j, AnalyticAt ℂ (fun q => Γ q i j) p) ∧ (∀ i j, AnalyticAt ℂ (fun q => (Γ q)⁻¹ i j) p) ∧
      (∀ i j, ‖Γ p i j‖ ≤ κC * Real.exp (-(θ * Blocks.dinf i.1.1.2 j.1.1.2))) ∧ IsUnit (Γ p) ∧
      ∀ i j, ‖(Γ p)⁻¹ i j‖ ≤ 2 / γ₀ * Real.exp (-(min (θ / 2) (γ₀ * θ / (6 * κC *
        (4 * Module.finrank ℝ (HS hG) * (2 / (1 - Real.exp (-(θ / 16)))) ^ 4 + 1))) * Blocks.dinf i.1.1.2 j.1.1.2))

/-- **The matrix of a transformation of the fields** in the coordinates of the step: `R(i, j)` is the complex
coordinate `tr(e_{a_i}^* (T δ_{b_j}e_{a_j})(b_i))` of the transformed field of `j` along the coordinate `i` (for a value
`Y = Σ_a x_ae_a ∈ 𝔤^c`, `tr(e_a^*Y) = x_a`, the basis being orthonormal for `Re tr X^*Y` and `tr e_ae_b` real). -/
def coordMat (S : SeqDom) (n : ℕ) (Λ Λ' : Set (Tor (ellT S.L S.mT)))
    (T : Form1 N (nn (hS S) S.mT S.k n) → Form1 N (nn (hS S) S.mT S.k n)) :
    Matrix (IdxO hG S n Λ') (IdxO hG S n Λ) ℂ := fun i j =>
  ntr (Matrix.conjTranspose ((hsBasis hG i.2 : ↥(lieSub hG)) : Matrix (Fin N) (Fin N) ℂ) *
    (T (fldO hG S n Λ j)) i.1.1.1 i.1.1.2)

/-- The values of a gauge transformation of `T^{(0)}` at the sites of `T^{(n)}`. -/
def levelGauge (S : SeqDom) (n : ℕ) (u : Site (SequenceAverages.N0 S) → GLN) :
    Site (nn (hS S) S.mT S.k n) → GLN :=
  fun z => u (crd S 0 (levelPoint S n z))

/-- The transport of a `1`-form by the isometry `x ↦ Px + t`. -/
def isoForm {m : ℕ} [NeZero m] (P : RetainedSmallField.SignedPerm) (t : Site m) (U : Config N m) (A : Form1 N m) : Form1 N m :=
  fun ν y => P.form U A ν (y - t)

open Classical in
/-- **`thm:unit-lattice`(iv), Covariance** (core l. 7869), at the pairs of (iii), the form being taken with
`V^{(n)}` the average of the configuration of the pair (`GamV`): (a) under a gauge transformation `u` of `T^{(0)}` with
values in `G` applied to the pair, the kernel of the form and the covariance at the transformed pair are those at the
pair conjugated by the values of `u` at the sites of `T^{(n)}`: `Γ' = RΓRᵀ`, `Γ'⁻¹ = RΓ⁻¹Rᵀ` with `R` the orthogonal
matrix of `B ↦ Ad_{ū}B`;
(b) under an isometry `r = (P, t)` of the torus mapping `T^{(n+1)}` onto itself and preserving the domains, they are
transported: with `R` the (invertible) matrix of the transport `B ↦ P_*B(· − t)` of the fields of `T^{(n)}` at
`V^{(n)}` and `Λ` replaced by `rΛ`, `RᵀΓ'R = Γ` and `Γ'⁻¹ = RΓ⁻¹Rᵀ` (the transport of a reversed bond is
`−Ad_{V^{(n)}(b)}⁻¹`, not orthogonal at a complex `V^{(n)}`). -/
def UnitLatticeIVStatement : Prop :=
  ∀ (R₀ : SeqDom), 28 ≤ R₀.L →
  ∃ (M₁ R₁ : ℕ) (ϱ a : ℝ), 0 < a ∧
  ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → M₁ ≤ S.L ^ S.mM →
    6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    10 * S.L ^ S.mM < S.L ^ S.mT → S.Ω (n + 2) = ∅ →
  ∀ ΩD : Set (Tor (ellT S.L S.mT)), (oldSeq S n).IsWide ΩD →
    (ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
      C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) ∧
      ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) c) →
    (∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD) →
  ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 < α₀ → RetainedGauge.RegularField S hG U α₀ →
    ((S.L ^ S.mM : ℕ) : ℝ) * α₀ ≤ a →
  ∀ p ∈ PairDomain hG (oldSeq S n) U a,
    let W := moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)
    -- (a) the gauge transformations
    (∀ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.carrier) →
      ∀ Λ : Set (Tor (ellT S.L S.mT)),
        let Γ := GamV hG S n ΩD W p.2 (Vq (hS S) S.mT S.k W n) Λ
        let Γ' := GamV hG S n ΩD (W.gauge u) (RelativeAverage.AdF u p.2) (Vq (hS S) S.mT S.k (W.gauge u) n) Λ
        let R := coordMat hG S n Λ Λ (RelativeAverage.AdF (levelGauge S n u))
        R * R.transpose = 1 ∧ Γ' = R * Γ * R.transpose ∧ Γ'⁻¹ = R * Γ⁻¹ * R.transpose) ∧
    -- (b) the isometries
    (∀ ri : RetainedSmallField.TorusIsometry S (n + 1),
      (∀ j z, z ∈ S.Ω j ↔ ri.P.applyT z + S.ef ri.t ∈ S.Ω j) → (∀ z, z ∈ ΩD ↔ ri.P.applyT z + S.ef ri.t ∈ ΩD) →
      ∀ Λ : Set (Tor (ellT S.L S.mT)),
        let Λ' := (fun z => ri.P.applyT z + S.ef ri.t) '' Λ
        let Wr := RetainedSmallField.isometryConfig S ri W
        let Γ := GamV hG S n ΩD W p.2 (Vq (hS S) S.mT S.k W n) Λ
        let Γ' := GamV hG S n ΩD Wr (isoForm ri.P ri.t W p.2) (Vq (hS S) S.mT S.k Wr n) Λ'
        let R := coordMat hG S n Λ Λ' (isoForm ri.P (crd S n (S.ef ri.t)) (Vq (hS S) S.mT S.k W n))
        (∃ Rinv : Matrix (IdxO hG S n Λ) (IdxO hG S n Λ') ℂ, R * Rinv = 1 ∧ Rinv * R = 1) ∧
          R.transpose * Γ' * R = Γ ∧ Γ'⁻¹ = R * Γ⁻¹ * R.transpose)

end Pairs

end RetainedUnit
end CoreLean

end
