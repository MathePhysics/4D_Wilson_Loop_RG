module

public import CoreLean.WilsonLoop.Core.CoordinateSetting
public import CoreLean.WilsonLoop.Core.PairConcreteBridge
public import CoreLean.WilsonLoop.Core.SequenceMeanTransports
public import CoreLean.WilsonLoop.Core.UnitGaugeFixing

/-!
# The form of the unit lattice at a pair

A step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:unit-form`) integrates the
fluctuation against a Gaussian measure whose covariance is the inverse of the *form of the unit
lattice* (`eq:unit-form`),

`⟨B, Δ^{(n)} B⟩ = ⟨B, ((Q G_1 Q^*)^{-1} - 𝖺) B⟩ - 2 ⟨H_1 h C̃^{(2)}(B), 𝐉⟩ + 𝐆^{(2)}(B)`,

a quadratic form in the functions `B` on the bonds `𝖻(𝒪)` of `T^{(n)}`, formed at a pair
`(𝐔, 𝐉)` of the *old sequence* `𝕋 ⊃ Ω_1 ⊃ ⋯ ⊃ Ω_n`: `G_1`, `H_1 = G_1 Q^*(Q G_1 Q^*)^{-1}` are
the operators of `def:landau-operators`(iv) of that sequence at the pair, `𝖺` the constant of the
constraint forms (`eq:constraint-forms`), `h`, `C̃^{(2)}` the maps of `def:unit-average` at the
average `V^{(n)} = M^n(𝐔)`, and `𝐆^{(2)}` the gauge-fixing form of `eq:unit-gauge-fixing`
(`Core/UnitGaugeFixing.lean`).  A function `B` on `𝖻(𝒪)` is regarded as the function on the bonds
of the layers of the old sequence which equals `a_n^{-1} B` on the layer `n` and vanishes on the
other layers.

This file defines the form for any sequence of domains in upstream's model (`Lattices.SeqDom`),
any pair `(𝐔, 𝐉)` on its fine lattice (complex, so that the form at the complex pairs of
`thm:unit-lattice`(iii) is the same definition), any `𝖺`, any scale `n < k` and any sets of bonds
and sites of the unit lattice of `T^{(n+1)}`; the step of the Core takes the old sequence of a
step, the background pair and `𝖺 = 1` (`Core/UnitCovariance.lean`).

## Main definitions

* `CoreLean.WilsonLoop.unitC2Bilin r L V`: the symmetric bilinear map whose diagonal is
  `C̃^{(2)}` (`unitC2Bilin_self`), half the second derivative of `C̃` at `0`.
* `CoreLean.WilsonLoop.pairData S r U J aa`: the pair `(𝐔, 𝐉)` with the parameters of the Core
  (the average with the logarithm on the ball of radius `r`, the Dirichlet domain `𝕋`) as
  upstream's `PairConcrete.Data`.
* `CoreLean.WilsonLoop.unitConfig S r U n e`: the average `V^{(n)} = M^n(𝐔)`, read on the unit
  lattice of `T^{(n+1)}` along an identification `e` of the sizes.
* `CoreLean.WilsonLoop.layerEmbed S n e`: a form `B` of the unit lattice as the function on the
  bonds of the layers equal to `a_n^{-1} B` on the layer `n` and to `0` elsewhere.
* `CoreLean.WilsonLoop.UnitFormData N L m`: the data of the form: the sequence, the pair, `𝖺`,
  the scale, the sets of the coordinates and the sites of `𝐆^{(2)}`.
* `CoreLean.WilsonLoop.UnitFormData.HasMeanTransports d`: the transports which the form reads are
  holomorphic means: those of the averages `M^j(𝐔)` read by the operators of the pair
  (`PairConcrete.Data.HasMeanTransports`) and those of `V^{(n)}` at the sites of `𝐆^{(2)}`.
* `CoreLean.WilsonLoop.unitForm hG d`: the symmetric bilinear form whose diagonal is
  `eq:unit-form`, with the operator `(Q G_1 Q^*)^{-1} - 𝖺` of `PairConcrete.blockOperator`
  (`Core/PairConcreteBridge.lean`).

## Main statements

* `CoreLean.WilsonLoop.unitForm_self`: `eq:unit-form`.
* `CoreLean.WilsonLoop.isSymm_unitForm`: the form is symmetric.
* `CoreLean.WilsonLoop.unitForm_congr_radius`: what the form reads of the radius of the logarithm.
* `CoreLean.WilsonLoop.unitC2Bilin_apply_congr_config`: the polar form of `C̃^{(2)}` at `c` reads
  the configuration on the blocks `B^1(c)` only.

## Implementation notes

* **A bilinear form.**  The Core writes `Δ^{(n)}` as a quadratic form and uses "the symmetric
  bilinear form of `eq:unit-form`" (`def:unit-walks`(iii)).  `unitForm` is that bilinear form:
  the symmetrisation `½ (β + β^T)` of the bilinear form `β` obtained by writing each term of
  `eq:unit-form` with two arguments (`C̃^{(2)}` through its polar form `unitC2Bilin`); its diagonal
  is `eq:unit-form` (`unitForm_self`).  It is complex bilinear, so that it serves the complex pairs
  and the complex fluctuations of `thm:unit-lattice`(iii) without a new definition.
* **Forms on all bonds.**  The Core's `B` is a function on `𝖻(𝒪)`.  Here it is any form of the
  unit lattice; `layerEmbed` reads its values on the bonds of the layer `n` of the sequence, which
  contain `𝖻(𝒪)` in a step, and `unitH`, `unitC2` and `unitGaugeForm` read it on the bonds of
  the blocks of `𝖼'` and of the sites of `𝐆^{(2)}`.  On the forms supported on `𝖻(𝒪)` the form
  is the Core's.
* **Total definitions.**  `G_1`, `H_1` and `(Q G_1 Q^*)^{-1}` are upstream's compressed inverses
  (`CompressedInverse.cinv`, junk where the inverse does not exist), `h` and `C̃^{(2)}` are total
  (`Core/UnitAverage.lean`), the transports of `𝐆^{(2)}` too (`Core/UnitGaugeFixing.lean`); the
  Core defines the form only "at a pair at which [these objects] exist", and the statements about
  it carry the hypotheses under which they do.  The only choice in these definitions which depends
  on the pair is that of the transports of the blocks (`MeanTransports.meanV`), read by `Q`, `Q'`
  and `𝖢^{(2)}` of the pair and by `𝐆^{(2)}`; `UnitFormData.HasMeanTransports` asks that all of
  them be the means of `lem:group-mean`.
* **Bundled data.**  The parameters of the form are bundled in `UnitFormData`, so that the
  generic lemmas apply to the form of a step (`DomainSeq.stepData`) without restatement.
* **The parameters of the pair.**  Upstream's operators take the domain and the logarithm of the
  averages, the constant `𝖺` and the Dirichlet domain as data (`PairConcrete.Data`).  The Core's
  averages are `M` of `def:average` with the logarithm on the ball of radius `r_G`
  (`Average.InBall r`, `Average.logU`; upstream's `Mpow` with these is our iterated average,
  `toConfig_fieldAverage_cast`), and the step's operators are those of the torus (no Dirichlet
  boundary): `pairData` fixes these.  `𝖺` stays a parameter (the Core takes `𝖺 = 1` from
  `thm:propagators` on).
* **Lattices.**  The unit lattice of `T^{(n+1)}` is the lattice with `L * m` sites per side,
  identified with upstream's `T^{(n)}` (`nn (hS S) m_𝕋 k n` sites per side) along `nn_eq`, the
  coarse lattice `T^{(n+1)}` having `m` sites per side; in a step `L` is the block factor and
  `m = nn (hS S) m_𝕋 k (n + 1)` up to this identification.

## References

* Core, `def:operators`, `eq:constraint-forms`, `def:landau-operators`, `def:unit-average`,
  `def:unit-form`, `eq:unit-form`, `def:unit-walks`(iii).
-/

@[expose] public section

open Matrix LinearMap

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open Lattices SequenceIndex MultiscaleAverages ConcretePairing SequenceAverages CompressedInverse
  SequenceOperators PairConcrete

/-! ### The polar form of `C̃^{(2)}` -/

section UnitC2

variable {m : ℕ} (r : ℝ) (L : ℕ) [NeZero (L * m)] (V : Config N (L * m))

/-- **The polar form of `C̃^{(2)}`** (Core, `def:unit-average`(i)): the bilinear map
`(B, B') ↦ ½ D²C̃(0)(B, B')` at each bond, whose diagonal is `C̃^{(2)}` (`unitC2Bilin_self`). -/
def unitC2Bilin : Form1 N (L * m) →ₗ[ℂ] Form1 N (L * m) →ₗ[ℂ] Form1 N m :=
  LinearMap.mk₂ ℂ
    (fun B B' μ y ↦ (2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ fun B ↦ unitC r L V B μ y) 0 B B')
    (fun B B' B'' ↦ by funext μ y; simp [smul_add])
    (fun t B B' ↦ by funext μ y; simp [smul_comm t])
    (fun B B' B'' ↦ by funext μ y; simp [smul_add])
    (fun t B B' ↦ by funext μ y; simp [smul_comm t])

variable {r L V}

/-- The value of the polar form of `C̃^{(2)}`. -/
theorem unitC2Bilin_apply (B B' : Form1 N (L * m)) (μ : Fin 4) (y : Site m) :
    unitC2Bilin r L V B B' μ y =
      (2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ fun B ↦ unitC r L V B μ y) 0 B B' :=
  rfl

/-- **The diagonal of the polar form is `C̃^{(2)}`.** -/
theorem unitC2Bilin_self (B : Form1 N (L * m)) : unitC2Bilin r L V B B = unitC2 r L V B := by
  funext μ y
  rw [unitC2Bilin_apply, unitC2, iteratedFDeriv_two_apply]

/-- **Locality of the polar form of `C̃^{(2)}`**: two configurations which agree on the bonds of
the blocks `B^1(c)` have the same polar form at `c` (`unitC_congr_config`), for odd `L` and
`m ≥ 2`. -/
theorem unitC2Bilin_apply_congr_config (hL : Odd L) (hm : 2 ≤ m) {V' : Config N (L * m)}
    {μ : Fin 4} {y : Site m}
    (h : ∀ σ w, blockPair L μ y w → blockPair L μ y (w + unit _ σ) → V σ w = V' σ w)
    (B B' : Form1 N (L * m)) :
    unitC2Bilin r L V B B' μ y = unitC2Bilin r L V' B B' μ y := by
  simp only [unitC2Bilin_apply, unitC_congr_config hL hm h]

end UnitC2

/-! ### The pair, the average and the functions on the layers -/

section Pair

variable (S : SeqDom) (r : ℝ) (U : Config N (SequenceAverages.N0 S))
  (J : Form1 N (SequenceAverages.N0 S)) (aa : ℝ)

/-- **A pair `(𝐔, 𝐉)` of a sequence with the parameters of the Core** (Core, `def:pair`,
`def:operators`, `def:dirichlet-domain`), as upstream's `PairConcrete.Data`: the averages `M` of
`def:average` with the logarithm on the ball of radius `r` (`Average.InBall r`, `Average.logU`),
the constant `𝖺` of the constraint forms, and the Dirichlet domain `𝕋` (no boundary condition). -/
def pairData : PairConcrete.Data S N where
  inN := Average.InBall r
  log := Average.logU
  U := U
  J := J
  aa := aa
  ΩD := Set.univ

variable {L m : ℕ} (n : ℕ) (e : nn (hS S) S.mT S.k n = L * m)

/-- **The average `V^{(n)} = M^n(𝐔)` on the unit lattice of `T^{(n+1)}`** (Core, `def:unit-form`:
"with `V^{(n)} := M^n(𝐔)` in the place of `eq:evaluation-field`"): upstream's iterated average
`Mpow` with the domain and the logarithm of the Core, read on the lattice with `L * m` sites per
side along `e`. -/
def unitConfig : Config N (L * m) :=
  (Mpow (hS S) S.mT S.k (Average.InBall r) Average.logU U n).cast e

/-- **A form of the unit lattice as a function on the bonds of the layers** (Core,
`def:unit-form`: "a function `B` on `𝖻(𝒪)` [is] regarded as the function on the bonds of the
layers of the old sequence which equals `a_n^{-1} B` on `𝖻(𝒪)` and zero elsewhere"): at a bond
`c = (n, y, μ)` of the layer `n` the value `a_n^{-1} B(μ, y)`, `y` read on the unit lattice along
`e`, and `0` at the bonds of the other layers. -/
def layerEmbed : Form1 N (L * m) →ₗ[ℂ] (LBond S → Mat) :=
  LinearMap.pi fun c ↦ if c.1.1 = n then
    ((sp S.L S.k n : ℝ) : ℂ)⁻¹ • (LinearMap.proj ((crd S n c.1.2.1).cast e) ∘ₗ
      LinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ Site (L * m) → Mat) c.1.2.2)
  else 0

variable {S n e}

/-- On the layer `n`, `layerEmbed` is `a_n^{-1} B`. -/
theorem layerEmbed_apply_of_scale_eq (B : Form1 N (L * m)) {c : LBond S} (hc : c.1.1 = n) :
    layerEmbed S n e B c = ((sp S.L S.k n : ℝ) : ℂ)⁻¹ • B c.1.2.2 ((crd S n c.1.2.1).cast e) := by
  simp [layerEmbed, hc]

/-- Off the layer `n`, `layerEmbed` vanishes. -/
theorem layerEmbed_apply_of_scale_ne (B : Form1 N (L * m)) {c : LBond S} (hc : c.1.1 ≠ n) :
    layerEmbed S n e B c = 0 := by
  simp [layerEmbed, hc]

end Pair

/-! ### The data of the form -/

/-- **The data of the form of the unit lattice** (Core, `def:unit-form`): a sequence of domains in
upstream's model (in a step, the old sequence), a pair `(𝐔, 𝐉)` on its fine lattice, with the
averages `M` of the logarithm on the ball of radius `r` and the constant `𝖺` of the constraint
forms, a scale `n` whose lattice `T^{(n)}` is the unit lattice with `L * m` sites per side of a
block lattice with `m` sites per side, the sets of the coordinates (`def:coordinate-setting`(i):
the set `𝖼'` of bonds of the block lattice of `h`, in a step `𝖼(𝒪)`), and the set of sites of the
block lattice of `𝐆^{(2)}` (in a step `Γ_{n+1}`).  The pair is complex (a configuration in
`GL(N, ℂ)` and a complex current), so that the complex pairs of `thm:unit-lattice`(iii) are data
of the same kind. -/
@[ext]
structure UnitFormData (N L m : ℕ) where
  /-- The sequence of domains, in upstream's model. -/
  S : SeqDom
  /-- The radius of the logarithm of the averages `M` (`def:average`). -/
  r : ℝ
  /-- The configuration `𝐔` of the pair, on the fine lattice. -/
  U : Config N (SequenceAverages.N0 S)
  /-- The current `𝐉` of the pair, a `1`-form of the fine lattice. -/
  J : Form1 N (SequenceAverages.N0 S)
  /-- The constant `𝖺` of the constraint forms (`eq:constraint-forms`). -/
  aa : ℝ
  /-- The scale `n` of the unit lattice. -/
  n : ℕ
  /-- The lattice `T^{(n)}` of the sequence has `L * m` sites per side. -/
  nn_eq : nn (hS S) S.mT S.k n = L * m
  /-- The sets of the coordinates; `sets.coarse` is the set of bonds of the block lattice of `h`. -/
  sets : CoordinateSets L m
  /-- The set of sites of the block lattice of the gauge-fixing form `𝐆^{(2)}`. -/
  gaugeSites : Finset (Site m)

namespace UnitFormData

variable {L m : ℕ} (d : UnitFormData N L m)

/-- The pair of the data as upstream's `PairConcrete.Data` (`pairData`). -/
def pair : PairConcrete.Data d.S N :=
  pairData d.S d.r d.U d.J d.aa

/-- The average `V^{(n)} = M^n(𝐔)` of the data on the unit lattice (`unitConfig`). -/
def config : Config N (L * m) :=
  unitConfig d.S d.r d.U d.n d.nn_eq

/-- A form of the unit lattice as a function on the bonds of the layers (`layerEmbed`). -/
def embed : Form1 N (L * m) →ₗ[ℂ] (LBond d.S → Mat) :=
  layerEmbed d.S d.n d.nn_eq

/-- **The transports which the form reads are holomorphic means** (Core, `def:unit-form`: "a pair
at which the operators `G_1` and `H_1` [...] of the old sequence exist [...] and the transports
`V^{(n)}(y, x)`, `y ∈ Γ_{n+1}`, [...] are defined"; `def:group-mean`, `lem:group-mean`): the
transports of the averages `M^j(𝐔)` read by the operators `Q`, `Q^*`, `𝖢^{(2)}`, `Q'`, `Q'^*` of
the pair, which make up `G_1`, `H_1` and `(Q G_1 Q^*)^{-1}`, are means
(`PairConcrete.Data.HasMeanTransports`), and so are the transports of `V^{(n)} = M^n(𝐔)` at the
blocks of the sites of `𝐆^{(2)}` (`Config.HasBlockMeanTransports`).  The transports are the only
objects of the form whose total definitions involve a choice depending on the pair
(`MeanTransports.meanV`); under this condition that choice is the unique mean, holomorphic and
covariant. -/
structure HasMeanTransports [NeZero (L * m)] : Prop where
  /-- The transports read by the operators of the pair are means. -/
  pair : d.pair.HasMeanTransports
  /-- The transports of `V^{(n)}` at the blocks of the sites of `𝐆^{(2)}` are means. -/
  gaugeSites : d.config.HasBlockMeanTransports L d.gaugeSites

end UnitFormData

/-! ### The form of the unit lattice -/

section Form

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]
  (d : UnitFormData N L m)

/-- The bilinear form `(B, B') ↦ ⟨B, ((Q G_1 Q^*)^{-1} - 𝖺) B'⟩` of the first term of
`eq:unit-form`, with the pairing `Σ_c a_c⁴ tr μ(c) μ'(c)` of the functions on the bonds of the
layers (`def:landau-operators`(ii)). -/
def unitFormBlock : LinearMap.BilinForm ℂ (Form1 N (L * m)) :=
  (pairLB d.S N).compl₁₂ d.embed (blockOperator hG d.S d.pair ∘ₗ d.embed)

/-- The bilinear form `(B, B') ↦ ⟨H_1 h C̃^{(2)}(B, B'), 𝐉⟩` of the second term of `eq:unit-form`,
with the pairing `eq:pairing` of `1`-forms of `T^{(0)}` and the polar form of `C̃^{(2)}`. -/
def unitFormCurrent : LinearMap.BilinForm ℂ (Form1 N (L * m)) :=
  (unitC2Bilin d.r L d.config).compr₂
    ((pairForm1 (aC d.S)).flip d.J ∘ₗ H1 d.S hG d.pair ∘ₗ d.embed ∘ₗ
      (unitH d.r L d.config d.sets.coarse).toLinearMap)

/-- The gauge-fixing form `𝐆^{(2)}` of the third term of `eq:unit-form` (`eq:unit-gauge-fixing`),
formed with the transports of the blocks at `V^{(n)}` and the sites of `𝐆^{(2)}` of the data. -/
abbrev unitFormGauge : LinearMap.BilinForm ℂ (Form1 N (L * m)) :=
  unitGaugeForm L d.config d.gaugeSites

/-- The bilinear form `β` whose diagonal is the right side of `eq:unit-form`; `unitForm` is its
symmetrisation. -/
def unitFormSum : LinearMap.BilinForm ℂ (Form1 N (L * m)) :=
  unitFormBlock hG d - (2 : ℂ) • unitFormCurrent hG d + unitGaugeForm L d.config d.gaugeSites

/-- **The form of the unit lattice** (Core, `def:unit-form`(ii), `eq:unit-form`): the symmetric
bilinear form whose diagonal is
`⟨B, ((Q G_1 Q^*)^{-1} - 𝖺) B⟩ - 2 ⟨H_1 h C̃^{(2)}(B), 𝐉⟩ + 𝐆^{(2)}(B)` (`unitForm_self`), at the
pair `(𝐔, 𝐉)` of the data, with the maps `h`, `C̃^{(2)}` and the transports of the blocks at
`V^{(n)} = M^n(𝐔)`, the set `𝖼'` of bonds of `h` and the set of sites of `𝐆^{(2)}`. -/
def unitForm : LinearMap.BilinForm ℂ (Form1 N (L * m)) :=
  (2 : ℂ)⁻¹ • (unitFormSum hG d + (unitFormSum hG d).flip)

variable {hG d}

omit [NeZero (L * m)] in
/-- The value of the first term. -/
theorem unitFormBlock_apply (B B' : Form1 N (L * m)) :
    unitFormBlock hG d B B' = pairLB d.S N (d.embed B) (blockOperator hG d.S d.pair (d.embed B')) :=
  rfl

/-- The value of the second term. -/
theorem unitFormCurrent_apply (B B' : Form1 N (L * m)) :
    unitFormCurrent hG d B B' = pairForm1 (aC d.S)
      (H1 d.S hG d.pair (d.embed (unitH d.r L d.config d.sets.coarse
        (unitC2Bilin d.r L d.config B B')))) d.J :=
  rfl

/-- The value of the form: the mean of `β(B, B')` and `β(B', B)`. -/
theorem unitForm_apply (B B' : Form1 N (L * m)) :
    unitForm hG d B B' = (2 : ℂ)⁻¹ * (unitFormSum hG d B B' + unitFormSum hG d B' B) := by
  simp [unitForm, LinearMap.BilinForm.flip_apply, mul_add]

/-- **`eq:unit-form`**: `⟨B, Δ^{(n)} B⟩ = ⟨B, ((Q G_1 Q^*)^{-1} - 𝖺) B⟩ - 2 ⟨H_1 h C̃^{(2)}(B), 𝐉⟩ +
𝐆^{(2)}(B)`. -/
theorem unitForm_self (B : Form1 N (L * m)) :
    unitForm hG d B B =
      pairLB d.S N (d.embed B) (blockOperator hG d.S d.pair (d.embed B)) -
        2 * pairForm1 (aC d.S) (H1 d.S hG d.pair (d.embed
          (unitH d.r L d.config d.sets.coarse (unitC2 d.r L d.config B)))) d.J +
        unitGaugeForm L d.config d.gaugeSites B B := by
  rw [unitForm_apply, ← two_mul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
  simp only [unitFormSum, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    unitFormBlock_apply, unitFormCurrent_apply, unitC2Bilin_self, smul_eq_mul]

/-- The form of the unit lattice is symmetric. -/
theorem unitForm_comm (B B' : Form1 N (L * m)) : unitForm hG d B B' = unitForm hG d B' B := by
  rw [unitForm_apply, unitForm_apply, add_comm]

/-- The form of the unit lattice is symmetric. -/
theorem isSymm_unitForm : (unitForm hG d).IsSymm :=
  ⟨fun B B' ↦ unitForm_comm B B'⟩

/-- **The form at another radius of the logarithm**: it reads the radius through the configuration
of the unit lattice, the operators of the pair and the first and second derivatives of the unit
average only.  If these agree at two radii, the two forms are equal. -/
theorem unitForm_congr_radius {r : ℝ}
    (hcfg : ({ d with r := r } : UnitFormData N L m).config = d.config)
    (hB : blockOperator hG d.S ({ d with r := r } : UnitFormData N L m).pair =
      blockOperator hG d.S d.pair)
    (hH : H1 d.S hG ({ d with r := r } : UnitFormData N L m).pair = H1 d.S hG d.pair)
    (hQ : unitQ r L d.config = unitQ d.r L d.config)
    (hC : unitC2Bilin r L d.config = unitC2Bilin d.r L d.config) :
    unitForm hG { d with r := r } = unitForm hG d := by
  simp only [unitForm, unitFormSum, unitFormBlock, unitFormCurrent, hcfg, hB, hH, hC, unitH,
    unitQc, hQ]
  rfl

end Form

end WilsonLoop

end CoreLean
