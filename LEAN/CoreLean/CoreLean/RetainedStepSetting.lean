module

public import CoreLean.RetainedUnitAverage
public import CoreLean.RetainedGaugedBound
public import CoreLean.RetainedVariationalProblem

@[expose] public section

/-!
# The setting of a step, the average on the unit lattice, and a setting of the coordinates

BALABAN_CORE.tex (`caba3218c234`), `def:step-setting`, `def:unit-average`, `def:coordinate-setting`.

The lattices `T^{(j)}` are `Site (nn h m k j)` in their own units (`MultiscaleAverages`), `L = 2h + 1`; a positive bond
of `T^{(j)}` is a pair `(μ, x)`, the bond `(x, x + e_μ)`; a site `y` of `T^{(j+1)}` is the site `up y = Ly` of
`T^{(j)}`, so that a positive bond `c = (μ, y)` of `T^{(j+1)}` has `c₋ = up y`, its blocks are the centred blocks of
`up y` and `up y + Le_μ`, and its average is `RelativeAverage.avgM V (up y) μ h` (`MultiscaleAverages.Mcfg_LogM`).

* `CoordSetting`: `def:coordinate-setting`, with the transformations `u_c` and the forms `A_c` of (iii) as data.
* `CoordSetting.Qt`, `Ct`, `Ct2`, `q`, `hmap`, `Cmap`: the objects of `def:unit-average` formed in a setting.
* `IsStepSequence`, `bO`, `cO`, `centralBond`, `bStar`, `StepData`, `StepData.Vn`: `def:step-setting`.
-/

open Matrix NormedSpace Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports AxialReference
  RelativeAverage MultiscaleAverages

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### A setting of the coordinates -/

section Coord

variable (h m k j : ℕ)

/-- The fine lattice `T^{(j)}`. -/
abbrev FineL := Site (nn h m k j)

/-- The coarse lattice `T^{(j+1)}`. -/
abbrev CoarseL := Site (nn h m k (j + 1))

/-- The first end `c₋ = up y` of a positive bond `c = (μ, y)` of `T^{(j+1)}`, a site of `T^{(j)}`. -/
abbrev cm (c : Fin 4 × CoarseL h m k j) : FineL h m k j := up h m k j c.2

/-- The central bond `b₀(c)` of a positive bond of `T^{(j+1)}`, a positive bond of `T^{(j)}`. -/
abbrev cb (c : Fin 4 × CoarseL h m k j) : Fin 4 × FineL h m k j := bZero (cm h m k j c) c.1 h

variable {h m k j}

/-- The bonds `f'` of `def:coordinate-setting`(ii): not in `b'`, both ends in one of the sets `B¹(c)`, `c ∈ c'`. -/
def fset (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j)) :
    Set (Fin 4 × FineL h m k j) :=
  {b | b ∉ bset ∧ ∃ c ∈ cset, BondBc (cm h m k j c) h c.1 b.1 b.2}

/-- **`def:coordinate-setting`**: a setting of the coordinates of the order `j`, with the transformations `u_c` and the
forms `A_c` of (iii), and the number `r₀` of `lem:unit-average-bond` as a parameter. -/
structure CoordSetting (G : GaugeGroup N) (r₀ : ℝ) (h m k j : ℕ) where
  /-- (i) the coarse bonds `c'` -/
  cset : Finset (Fin 4 × CoarseL h m k j)
  /-- (i) the fine bonds `b'` -/
  bset : Finset (Fin 4 × FineL h m k j)
  central_mem : ∀ c ∈ cset, cb h m k j c ∈ bset
  /-- (ii) the fixed field, a gauge field on `f'` -/
  fixed : Config N (nn h m k j)
  fixed_G : ∀ b ∈ fset cset bset, fixed b.1 b.2 ∈ G.carrier
  /-- (iii) the reference configuration on `b' ∪ f'` -/
  Vref : Config N (nn h m k j)
  Vref_fixed : ∀ b ∈ fset cset bset, Vref b.1 b.2 = fixed b.1 b.2
  /-- (iii) the transformations `u_c` -/
  u : Fin 4 × CoarseL h m k j → FineL h m k j → GLN
  /-- (iii) the forms `A_c` -/
  A : Fin 4 × CoarseL h m k j → Form1 N (nn h m k j)
  u_G : ∀ c ∈ cset, ∀ z, InBc (cm h m k j c) h c.1 z → u c z ∈ G.carrier
  u_cm : ∀ c ∈ cset, u c (cm h m k j c) = 1
  A_lieC : ∀ c ∈ cset, ∀ ν z, BondBc (cm h m k j c) h c.1 ν z → A c ν z ∈ G.lieC
  A_small : ∀ c ∈ cset, normC (cm h m k j c) h c.1 (A c) ≤ r₀ ^ 2 / (32 * (2 * h + 1 : ℝ) ^ 3)
  gauge_eq : ∀ c ∈ cset, ∀ ν z, BondBc (cm h m k j c) h c.1 ν z →
    (Vref.gauge (u c)) ν z = expU (Complex.I • A c ν z)

namespace CoordSetting

variable {G : GaugeGroup N} {r₀ : ℝ} (σ : CoordSetting G r₀ h m k j)

/-- The setting is real: `V^{ref}` is a gauge field on `b' ∪ f'`. -/
def IsReal : Prop :=
  ∀ b, (b ∈ σ.bset ∨ b ∈ fset σ.cset σ.bset) → σ.Vref b.1 b.2 ∈ G.carrier

/-- The central bonds. -/
def central : Set (Fin 4 × FineL h m k j) := cb h m k j '' σ.cset

/-- `b'^* = b' \ {b₀(c) | c ∈ c'}`. -/
def bStar : Set (Fin 4 × FineL h m k j) := {b | b ∈ σ.bset ∧ b ∉ σ.central}

/-- `(Q̃B)(c)` at `c ∈ c'`. -/
def Qt (B : Form1 N (nn h m k j)) (c : Fin 4 × CoarseL h m k j) : Mat :=
  RetainedUnit.Qt σ.Vref (cm h m k j c) c.1 h B

/-- `C̃(B)(c)`. -/
def Ct (B : Form1 N (nn h m k j)) (c : Fin 4 × CoarseL h m k j) : Mat :=
  RetainedUnit.Ct σ.Vref B (cm h m k j c) c.1 h

/-- `C̃^{(2)}(B)(c)`. -/
def Ct2 (B : Form1 N (nn h m k j)) (c : Fin 4 × CoarseL h m k j) : Mat :=
  RetainedUnit.Ct2 σ.Vref B (cm h m k j c) c.1 h

/-- `q_c`. -/
def q (c : Fin 4 × CoarseL h m k j) : Mat →L[ℂ] Mat := qc σ.Vref (cm h m k j c) c.1 h

/-- `(Lq_c)⁻¹`, the inverse in the algebra of the linear maps of `M_N(ℂ)` (`Ring.inverse`). -/
def qinv (c : Fin 4 × CoarseL h m k j) : Mat →L[ℂ] Mat :=
  Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • σ.q c)

open Classical in
/-- **`h`** of `def:unit-average`(ii): `(hμ)(b₀(c)) = (Lq_c)⁻¹μ(c)`, zero on the other bonds. -/
def hmap (D : Fin 4 × CoarseL h m k j → Mat) : Form1 N (nn h m k j) :=
  ∑ c ∈ σ.cset, deltaB (cb h m k j c) (σ.qinv c (D c))

open Classical in
/-- The restriction of a form to `b'^*`, extended by zero. -/
def restrictStar (B : Form1 N (nn h m k j)) : Form1 N (nn h m k j) :=
  fun ν z => if (ν, z) ∈ σ.bStar then B ν z else 0

/-- **`C`** of `def:unit-average`(iii): `CB̃ = B̃ - hLQ̃B̃` for a function `B̃` on `b'^*`, extended by zero. -/
def Cmap (B : Form1 N (nn h m k j)) : Form1 N (nn h m k j) :=
  σ.restrictStar B - σ.hmap fun c => ((2 * h + 1 : ℕ) : ℂ) • σ.Qt (σ.restrictStar B) c

end CoordSetting

end Coord

/-! ### The setting of a step -/

section Step

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational RetainedGaugedBound

local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

/-- **`def:step-setting`**, the sequence: `0 ≤ n < k`, `Ω_j = ∅` for `j > n + 1`, the block size `M ≥ M_c`, and the
separation `R ≥ 27`. The number `M_c` of `def:minimal-sequence` is a parameter. -/
structure IsStepSequence (S : SeqDom) (n Mc : ℕ) : Prop where
  lt_k : n < S.k
  empty : ∀ j, n + 1 < j → S.Ω j = ∅
  block : Mc ≤ S.L ^ S.mM
  sep : 27 ≤ S.R

/-- A sequence of a step with the block size `M ≥ M_c'` is one with the block size `M ≥ M_c` for
every `M_c ≤ M_c'`. -/
theorem IsStepSequence.mono {S : SeqDom} {n Mc Mc' : ℕ} (hS : IsStepSequence S n Mc')
    (hM : Mc ≤ Mc') : IsStepSequence S n Mc :=
  ⟨hS.lt_k, hS.empty, hM.trans hS.block, hS.sep⟩

/-- The separation of the domains of a sequence of a step with the block size `M ≥ M_c ≥ L`
exceeds four blocks of the scale factor: `4L ≤ R M` (from `R ≥ 27`, `M ≥ L`), the hypothesis of
`step_box_regular`. -/
theorem IsStepSequence.four_mul_L_le {S : SeqDom} {n Mc : ℕ} (hstep : IsStepSequence S n Mc)
    (hL : S.L ≤ Mc) : 4 * S.L ≤ S.R * S.L ^ S.mM := by
  have h27 := hstep.sep
  have hb := hL.trans hstep.block
  nlinarith

/-- `𝒪 = Ω_{n+1}`. -/
abbrev stepO (S : SeqDom) (n : ℕ) : Set (Tor (ellT S.L S.mT)) := S.Ω (n + 1)

/-- **`def:step-setting`(i)**: `𝖻(𝒪)`, the positive bonds of `T^{(n)}` with at least one end in `𝒪`. -/
def bO (S : SeqDom) (n : ℕ) : Set (Fin 4 × Level[S,n]) :=
  {b | levelPoint S n b.2 ∈ stepO S n ∨ levelPoint S n (b.2 + unit _ b.1) ∈ stepO S n}

/-- **`def:step-setting`(i)**: `𝖼(𝒪)`, the positive bonds of `T^{(n+1)}` with at least one end in `𝒪`. -/
def cO (S : SeqDom) (n : ℕ) : Set (Fin 4 × Level[S,n + 1]) :=
  {c | levelPoint S (n + 1) c.2 ∈ stepO S n ∨ levelPoint S (n + 1) (c.2 + unit _ c.1) ∈ stepO S n}

/-- **`def:step-setting`(ii)**: the central bond `b₀(c)`. -/
abbrev centralBond (S : SeqDom) (n : ℕ) (c : Fin 4 × Level[S,n + 1]) : Fin 4 × Level[S,n] :=
  cb (hS S) S.mT S.k n c

/-- **`def:step-setting`(ii)**: `𝖻^*(𝒪) = 𝖻(𝒪) \ {b₀(c) | c ∈ 𝖼(𝒪)}`. -/
def bStarO (S : SeqDom) (n : ℕ) : Set (Fin 4 × Level[S,n]) := bO S n \ centralBond S n '' cO S n

/-- **`def:step-setting`(iii)**: the data `V` of the new sequence, regular with the constant `ε₁`, with
`4B₃ε₁ ≤ a^v₁` and `ε₁` within the range `εBF` in which `thm:background-field` holds, and the minimal configuration
`U_{n+1}` for `V` in the axial gauge. The constants `a^v₀, a^v₁, B₃` of `thm:minimiser` and `εBF` are parameters. -/
structure StepData {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (aV0 aV1 B₃ εBF : ℝ) where
  V : LBond S → GLN
  ε₁ : ℝ
  ε₁_nonneg : 0 ≤ ε₁
  ε₁_BF : ε₁ ≤ εBF
  ε₁_small : 4 * B₃ * ε₁ ≤ aV1
  V_G : ∀ c, V c ∈ G.carrier
  regular : RegularData S V ε₁
  U : Config N (SequenceAverages.N0 S)
  U_regular : RegularField S hG U (B₃ * ε₁)
  minimal : MinimalField S hG aV0 V U
  critical : CriticalField S hG U
  axial : ∀ p : BPt S, AxialOnBlock S p U

/-- **`eq:evaluation-field`**: `V^{(n)} = M^n(U_{n+1})`. -/
def StepData.Vn {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {aV0 aV1 B₃ εBF : ℝ}
    (D : StepData hG S aV0 aV1 B₃ εBF) (n : ℕ) : Config N (nn (hS S) S.mT S.k n) :=
  averaged S D.U n

end Step

end RetainedUnit
end CoreLean

end
