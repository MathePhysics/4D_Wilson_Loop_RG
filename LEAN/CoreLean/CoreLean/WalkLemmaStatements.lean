module

public import CoreLean.WalkLocalDomains
public import CoreLean.RetainedBondProjection
public import CoreLean.RetainedBlockComposition
public import CoreLean.UnitWalksStatement
public import CoreLean.WalkScalarDirichletTranspose
public import CoreLean.WalkUnits
public import CoreLean.LocalInverse
public import CoreLean.WalkProjI
public import CoreLean.WalkUnitsS
public import CoreLean.LayerPairStatement

@[expose] public section

/-! # The statements of the §11 walk lemmata (S3)

BALABAN_CORE.tex (`2c432bb53cdf`). The statements of the walk lemmata of §11 on the objects of `WalkFamilies.lean`.

* `ObjKind.IsBlockNorm`: the properties of the block norms of `def:block-bounds` which the lemmata use (the three
  kinds of the core have them): nonnegative, homogeneous, subadditive, continuous, dominating the norm of the object,
  and compatible with the restriction.
* `HasBlockBound`: `def:block-bounds`, "the block bound `(b, p, δ)` in `X`", with the weighted distance `d` and the
  spacing `a_{j(y)}` of the sequence.
* `paramCubes`, `walkParam`, `YSigma`: `def:parameter-operators`(i), (iii): the cubes `σ₀` of `π_n` (side `Ma_n`,
  `M = L^m` the block size of the new sequence) not contained in the centre `Y_c`, the parameter
  `s_ω = Π_{Δ ∈ σ₀, Δ ∩ X(ω) ≠ ∅} s(Δ)` (`eq:parameter-operator`), and `Y(σ) = Y_c ∪ ⋃_{Δ ∈ σ} Δ`. A cube meets
  `X(ω)` if it contains a fine site of `X(ω)`, the cubes `□̃^{r+9}` being sets of fine sites (`enl`).
* `opParam`: the operator with parameters `K(s) = Σ_ι s_ιK_ι` (`def:walk-expansion`), `ParamDefined`: the pairs on
  the bonds of `Y` at which it is defined.
* `WalkExpansionParametersStatement`: `lem:walk-expansion-parameters`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/- The gauge group, whose complexification supplies the complex gauge transformations of the covariance (W2) (core
l. 269); statements which do not take it as their own parameter take it from here. -/
variable (G : GaugeGroup N)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-! ### Block norms and block bounds -/

/-- **The properties of the block norms** of a kind of objects (`def:block-bounds`) which the lemmata use:
`[f]_y ≥ 0`, `[cf]_y = |c|[f]_y`, `‖f‖ ≤ C Σ_y [f]_y`. (The block norm of a source or a field at `y` is formed on the
block `Δ(y)` and its neighbourhood, so that a restriction to a set containing `y` only need not keep it; no property
of the restrictions is required here.) -/
structure ObjKind.IsBlockNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (κ : ObjKind (N := N) (S := S) E) :
    Prop where
  nonneg : ∀ U f y, 0 ≤ κ.blk U f y
  smul : ∀ U (c : ℂ) f y, κ.blk U (c • f) y = ‖c‖ * κ.blk U f y
  dominates : ∀ U, ∃ C : ℝ, ∀ f, ‖f‖ ≤ C * ∑ y, κ.blk U f y

/-- **Further properties of the block norms** of `def:block-bounds` which the operators with parameters use: each
`[·]_y` is a seminorm, continuous in the object; a fixed object has block norms continuous along the moves
`e^{ia₀A'}U` of the configuration (F591: through the transports `Ad_{𝐔(γ)}` of the field norm); `‖f‖ ≤ CΣ_y[f]_y`
with `C` independent of the configuration; the restrictions are compatible; and the action of a gauge transformation
is linear (the adjoint action at the sites), so that the covariance of the terms passes to their sums. -/
structure ObjKind.IsSeminormKind {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (κ : ObjKind (N := N) (S := S) E) : Prop where
  add_le : ∀ U f g y, κ.blk U (f + g) y ≤ κ.blk U f y + κ.blk U g y
  cont : ∀ U y, Continuous fun f => κ.blk U f y
  cont_move : ∀ (U : Config N (SequenceAverages.N0 S)) f y,
    Continuous fun A' : Form1 N (SequenceAverages.N0 S) => κ.blk (AverageHolo.moveC U A') f y
  dom : ∃ C : ℝ, ∀ U f, ‖f‖ ≤ C * ∑ y, κ.blk U f y
  rest_rest : ∀ X Y f, X ⊆ Y → κ.rest X (κ.rest Y f) = κ.rest X f
  act_clm : ∀ u, ∃ T : E →L[ℂ] E, ∀ f, κ.act u f = T f

open Classical in
/-- **The block bound `(b, p, δ)` in `X`** (`def:block-bounds`) at the configuration `U`: `Tf` depends on `f` on `X`
only, `[Tf]_y = 0` for `y ∈ 𝐁 \ X`, and `[Tf]_y ≤ b a_{j(y)}^p Σ_{y' ∈ 𝐁 ∩ X} e^{-δd(y, y')}[f]_{y'}` for
`y ∈ 𝐁 ∩ X`, the block norms formed at `U`. -/
def HasBlockBound {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] (κ₁ : ObjKind (N := N) (S := S) E₁) (κ₂ : ObjKind (N := N) (S := S) E₂)
    (U : Config N (SequenceAverages.N0 S)) (T : E₁ → E₂) (X : Set Fine) (b : ℝ) (p : ℤ) (δ : ℝ) : Prop :=
  (∀ f, T f = T (κ₁.rest X f)) ∧
  (∀ f (y : WalkLocal.Bp S), y.1 ∉ X → κ₂.blk U (T f) y = 0) ∧
  ∀ f (y : WalkLocal.Bp S), y.1 ∈ X →
    κ₂.blk U (T f) y ≤ b * WalkLocal.vectorBlockSpacing S y.1 ^ p *
      ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ X),
        Real.exp (-(δ * S.dF y.1 y'.1)) * κ₁.blk U f y'

/-! ### Operators with parameters -/

/-- The side `Ma_n` of the cubes of `π_n`, `M = L^m`. -/
abbrev piSide (m n : ℕ) : ℝ := RetainedSmallField.gridSide S (S.L ^ m) n

/-- **`σ₀`**: the centres of the cubes of `π_n` which are not contained in the centre `Y_c`. -/
def paramCubes (m n : ℕ) (Yc : Set Torus) : Set Torus :=
  {c | c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n) ∧ ¬ cell (piSide (S := S) m n) c ⊆ Yc}

variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- **The parameter `s_ω`** of a walk (`eq:parameter-operator`): the product of `s(Δ)` over the cubes `Δ ∈ σ₀` which
meet `X(ω)`. -/
def walkParam (m n : ℕ) (Yc : Set Torus) (s : Torus → ℂ) (ω : RWalk hD RW) : ℂ :=
  ∏ᶠ c ∈ {c | c ∈ paramCubes (S := S) m n Yc ∧ ∃ x ∈ ω.X, S.ef x ∈ cell (piSide (S := S) m n) c}, s c

/-- **`Y(σ)`** (`def:parameter-operators`(iii)), as a set of fine sites: `Y_c` with the cubes of `σ`. -/
def YSigma (m n : ℕ) (Yc : Set Torus) (σ : Set Torus) : Set Fine :=
  S.ef ⁻¹' (Yc ∪ ⋃ c ∈ σ, cell (piSide (S := S) m n) c)

/-- **The operator with parameters** `K(s) = Σ_ι s_ιK_ι` of a family (`def:walk-expansion`). -/
def opParam {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {I : Type*} (m n : ℕ) (Yc : Set Torus) (ω : I → RWalk hD RW)
    (K : I → Quad S N → E₁ →L[ℂ] E₂) (s : Torus → ℂ) (Φ : Quad S N) (f : E₁) : E₂ :=
  ∑' ι, walkParam m n Yc s (ω ι) • K ι Φ f

/-- `K(s)` is **defined** at a quadruple on the bonds of `Y` (`def:walk-expansion`): the quadruple is admissible on
`Y`, and `X(ω(ι)) ⊆ Y` for every `ι` with `s_ι ≠ 0`. -/
def ParamDefined {I : Type*} (m n : ℕ) (Yc : Set Torus) (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N))
    (ω : I → RWalk hD RW) (s : Torus → ℂ) (Y : Set Fine) (Φ : Quad S N) : Prop :=
  Admissible hD RW 𝔔 Y Φ ∧ ∀ ι, walkParam m n Yc s (ω ι) ≠ 0 → (ω ι).X ⊆ Y

/-- The number `N_𝒟 = 3(R_W + 1)(2R_W + 11)⁴` (the count before `lem:walk-expansion-product`). -/
def countND (RW : ℕ) : ℝ := 3 * (RW + 1) * (2 * RW + 11) ^ 4

/-- The parameters which vanish outside `σ`, with the values `t` on `σ`. -/
def extendParam (σ : Finset Torus) (t : σ → ℂ) : Torus → ℂ := by
  classical
  exact fun c => if h : c ∈ σ then t ⟨c, h⟩ else 0

/-! ### `lem:walk-expansion-parameters` -/

variable (hD RW)

/-- **`lem:walk-expansion-parameters`** (core l. 9737), in the setting of `def:parameter-operators`(i) (`L ≥ 28`; the
walk sequence `S` with the block size `M_w = L^{m_M}` and the separation `R ≥ 27(20 + 2R_W)L` (the core's `27M/M_w`), the
new block size `M = L^m ≥ (20 + 2R_W)LM_w` with `Ma_n` dividing the side of the torus (`m + n ≤ m_T + k`: `π_n` is a
partition of the torus), the top layer `n`; any Dirichlet domain of the walks), for finite-dimensional spaces of objects
with block norms with the properties of `def:block-bounds`: let a family of
walk terms on `𝔔` with the constants `(B, p, δ)` be given, `κ₁ ≥ 0`, `δM ≥ 2¹⁴κ₁`, and `s` with `|s(Δ)| ≤ e^{κ₁}`
on `σ₀`.
(i) at every quadruple on the bonds of `Y` at which `K(s)` is defined the series converges absolutely in the block
norms, uniformly in `s` (one summable majorant for all such `s`), and `K(s)` has the block bound
`(e^{16κ₁}N_𝒟B, p, δ/2)` in `Y`;
(ii) if `s` (with `|s(Δ)| ≤ e^{κ₁}`, the lemma's standing hypothesis) vanishes on `σ₀ \ σ`, every
term with `s_ι ≠ 0` has `X(ω(ι)) ⊆ Y(σ)`; so `K(s)` is defined at every
admissible quadruple on `Y(σ)`, `[K(s)f]_y = 0` off `Y(σ)`, `K(s)f` depends on `f` on `Y(σ)` only, `K(s)f` is
holomorphic in `((s(Δ))_{Δ ∈ σ}, (A', K, ψ, p))` for `|s(Δ)| < e^{κ₁}` and admissible quadruples on `Y(σ)` at a fixed
gauge field (along the families with values in `𝔤^c`, the directions of (W2)), and `K(s)` is covariant under the
complex gauge transformations mapping an admissible quadruple on `Y(σ)` to an admissible one;
The local domains are open (`IsLocalDomains`), and the kinds have the properties `IsSeminormKind`, among them the
two of F591 which make the convergence locally uniform in the pair.
(iii) if the family is an expansion of `K` at an admissible quadruple on `T^{(0)}`, `K(s)` is defined there for every
`s`, and `K(1, …, 1) = K`. -/
def WalkExpansionParametersStatement : Prop :=
  28 ≤ S.L → 27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ (m n : ℕ), (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m → S.Ω (n + 1) = ∅ → m + n ≤ S.mT + S.k →
  ∀ (Yc : Set Torus) {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] [FiniteDimensional ℂ E₁] [FiniteDimensional ℂ E₂] (κ₁ : ObjKind (N := N) (S := S) E₁) (κ₂ : ObjKind (N := N) (S := S) E₂), κ₁.IsBlockNorm → κ₂.IsBlockNorm →
  κ₁.IsSeminormKind → κ₂.IsSeminormKind →
  ∀ (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)), IsLocalDomains G 𝔔 →
  ∀ (B : ℝ) (p : ℤ) (δ : ℝ) {I : Type}
    (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → E₁ →L[ℂ] E₂),
    IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K →
  ∀ κp : ℝ, 0 ≤ κp → 0 < δ → 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m →
  let good := fun s : Torus → ℂ => ∀ c ∈ paramCubes (S := S) m n Yc, ‖s c‖ ≤ Real.exp κp
  -- (i)
  (∀ (Y : Set Fine) (Φ : Quad S N) f (y : WalkLocal.Bp S),
    ∃ maj : I → ℝ, Summable maj ∧ ∀ s, good s → ParamDefined m n Yc 𝔔 ω s Y Φ →
      ∀ ι, κ₂.blk Φ.U (walkParam m n Yc s (ω ι) • K ι Φ f) y ≤ maj ι) ∧
  (∀ s, good s → ∀ (Y : Set Fine) (Φ : Quad S N), ParamDefined m n Yc 𝔔 ω s Y Φ →
    (∀ f, Summable fun ι => walkParam m n Yc s (ω ι) • K ι Φ f) ∧
    HasBlockBound κ₁ κ₂ Φ.U (opParam m n Yc ω K s Φ) Y (Real.exp (16 * κp) * countND RW * B) p (δ / 2)) ∧
  -- (ii)
  (∀ (σ : Finset Torus), (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc →
    let Yσ := YSigma (S := S) m n Yc σ
    (∀ s, good s → (∀ c ∈ paramCubes (S := S) m n Yc, c ∉ σ → s c = 0) →
      (∀ ι, walkParam m n Yc s (ω ι) ≠ 0 → (ω ι).X ⊆ Yσ) ∧
      ∀ Φ, Admissible hD RW 𝔔 Yσ Φ →
        ParamDefined m n Yc 𝔔 ω s Yσ Φ ∧
        (∀ f (y : WalkLocal.Bp S), y.1 ∉ Yσ → κ₂.blk Φ.U (opParam m n Yc ω K s Φ f) y = 0) ∧
        (∀ f, opParam m n Yc ω K s Φ f = opParam m n Yc ω K s Φ (κ₁.rest Yσ f)) ∧
        ∀ u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.complexified) →
          Admissible hD RW 𝔔 Yσ (Φ.gauge u) →
          ∀ f, opParam m n Yc ω K s (Φ.gauge u) (κ₁.act u f) = κ₂.act u (opParam m n Yc ω K s Φ f)) ∧
    ∀ (U : Config N (SequenceAverages.N0 S)) (t : σ → ℂ)
      (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
        Form1 N (SequenceAverages.N0 S)) f
      {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (τ : W →L[ℂ] (σ → ℂ))
      (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
        Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))),
      (∀ c, ‖t c‖ < Real.exp κp) → (∀ w, LieCQuad G (v + φ w)) → Admissible hD RW 𝔔 Yσ (Quad.move U v) →
      AnalyticAt ℂ (fun w => opParam m n Yc ω K (extendParam σ (t + τ w)) (Quad.move U (v + φ w)) f) 0) ∧
  -- (iii)
  ∀ (Φ : Quad S N) (Kop : E₁ →L[ℂ] E₂), Admissible hD RW 𝔔 Set.univ Φ → IsWalkExpansion K Φ Kop →
    (∀ s, ParamDefined m n Yc 𝔔 ω s Set.univ Φ) ∧ ∀ f, opParam m n Yc ω K (fun _ => 1) Φ f = Kop f

/-! ### `lem:real-walk-families` -/

variable {hD RW}

/-- **`Ū(b) = (𝐔(b)^*)^{-1}`** (`lem:real-walk-families`). -/
def conjCfg (U : Config N (SequenceAverages.N0 S)) : Config N (SequenceAverages.N0 S) :=
  fun μ x => (star (U μ x))⁻¹

/-- **`q̄ = (Ū, K^*, ψ^*, p^*)`**, the adjoints taken at every point. A quadruple is real if `q̄ = q`. -/
def Quad.conj (Φ : Quad S N) : Quad S N :=
  ⟨conjCfg Φ.U, fun μ ν x => (Φ.K μ ν x).conjTranspose, fun x => (Φ.ψ x).conjTranspose,
    fun μ x => (Φ.p μ x).conjTranspose⟩

/-- `ū = (u^*)^{-1}` for a complex gauge transformation. -/
def conjGauge (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  fun x => (star (u x))⁻¹

/-- **Conjugation invariance** of a family of local domains, as the property which `lem:real-walk-families`(i) gives
the families defined by bounds of the kind `eq:cube-setting` and by bounds of norms and Hölder moduli: each set
contains `q̄` whenever it contains `q`. -/
def ConjInvariant (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) : Prop :=
  ∀ q r Φ, Φ ∈ 𝔔 q r → Φ.conj ∈ 𝔔 q r

/-- **The adjoint on a kind of objects** with values in `𝔤^c`: the pointwise adjoint `f ↦ f^*` (an antilinear
continuous involution keeping the block norms and commuting with the restrictions, `Ad_{ū}f^* = (Ad_uf)^*`), and the
set of the objects with values in `𝔤^c` (a complex subspace closed under the adjoint). An object has values in `𝔤` if
it lies in `lieC` and `f^* = f`. -/
structure ObjKind.ConjStr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (κ : ObjKind (N := N) (S := S) E) where
  star : E → E
  lieC : Submodule ℂ E
  star_star : ∀ f, star (star f) = f
  star_add : ∀ f g, star (f + g) = star f + star g
  star_smul : ∀ (c : ℂ) f, star (c • f) = starRingEnd ℂ c • star f
  cont : Continuous star
  blk_star : ∀ U f y, κ.blk (conjCfg U) (star f) y = κ.blk U f y
  rest_star : ∀ X f, κ.rest X (star f) = star (κ.rest X f)
  act_star : ∀ u f, κ.act (conjGauge u) (star f) = star (κ.act u f)
  lieC_star : ∀ f ∈ lieC, star f ∈ lieC

variable (hD RW) in
/-- **`lem:real-walk-families`** (core l. 9762).
(i) For a gauge field `U` (values in `G`), the conjugate of the quadruple `(e^{ia₀A''}U, K, ψ, p)` is
`(e^{ia₀A''^*}U, K^*, ψ^*, p^*)`; the local domains of §11 (`𝔔_w`, `𝔔_u`, `𝔔^γ_v`, `𝔔_Y`, `𝔔_X`, `𝔔_Γ`, `𝔔'_Γ`,
`𝔔_{ΓX}`, with any numbers) are conjugation invariant; and for a conjugation invariant family the conjugate of an
admissible quadruple is admissible.
(ii) For a family of walk terms on conjugation invariant local domains with the constants `(B, p, δ)`, between objects
with values in `𝔤^c`, the operators `𝒦^♯_ι(q) = ½(𝒦_ι(q) + \overline{𝒦_ι(q̄)})`, `\bar{𝒦}μ = (𝒦μ^*)^*`, form a family of
walk terms on the same local domains with the same walks, numbers and constants; at a real quadruple they map the
objects with values in `𝔤` to such objects; and if the family is an expansion of `𝒦` at a real quadruple on `T^{(0)}`
at which `𝒦` maps the objects with values in `𝔤` to such objects, so is `(𝒦^♯_ι)`, on the objects with values in
`𝔤^c`. -/
def RealWalkFamiliesStatement (G : GaugeGroup N) : Prop :=
  28 ≤ S.L →
  -- (i)
  (∀ (U : Config N (SequenceAverages.N0 S)) v, (∀ μ x, U μ x ∈ G.carrier) →
    (Quad.move U v).conj = Quad.move U (fun μ x => (v.1 μ x).conjTranspose,
      fun μ ν x => (v.2.1 μ ν x).conjTranspose, fun x => (v.2.2.1 x).conjTranspose,
      fun μ x => (v.2.2.2 μ x).conjTranspose)) ∧
  (∀ (ccube cE cGam cGam' cw γ β : ℝ) (RX RW' n : ℕ),
    ConjInvariant (Qw (hM := hM) (hR := hR) (N := N) G cw) ∧
    ConjInvariant (Qu (hM := hM) (hR := hR) (N := N) G ccube) ∧
    ConjInvariant (Qv (hM := hM) (hR := hR) (N := N) G ccube γ β) ∧
    ConjInvariant (QY (hM := hM) (hR := hR) (N := N) G ccube cE RX) ∧
    ConjInvariant (QX (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ∧
    ConjInvariant (QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam) ∧
    ConjInvariant (QGam' (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW' n cGam') ∧
    ConjInvariant (QGamX (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW' n cGam' γ β)) ∧
  (∀ 𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N), ConjInvariant 𝔔 →
    ∀ Y Φ, Admissible hD RW 𝔔 Y Φ → Admissible hD RW 𝔔 Y Φ.conj) ∧
  -- (ii)
  ∀ {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (κ₁ : ObjKind (N := N) (S := S) E₁) (κ₂ : ObjKind (N := N) (S := S) E₂) (c₁ : κ₁.ConjStr) (c₂ : κ₂.ConjStr)
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)), ConjInvariant 𝔔 →
  ∀ (B : ℝ) (p : ℤ) (δ : ℝ) {I : Type} (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → E₁ →L[ℂ] E₂),
    IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K → (∀ ι Φ f, f ∈ c₁.lieC → K ι Φ f ∈ c₂.lieC) →
  ∃ K' : I → Quad S N → E₁ →L[ℂ] E₂,
    (∀ ι Φ f, K' ι Φ f = (1 / 2 : ℂ) • (K ι Φ f + c₂.star (K ι Φ.conj (c₁.star f)))) ∧
    IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K' ∧
    (∀ ι Φ, Φ.conj = Φ → ∀ f ∈ c₁.lieC, c₁.star f = f →
      K' ι Φ f ∈ c₂.lieC ∧ c₂.star (K' ι Φ f) = K' ι Φ f) ∧
    ∀ (Φ : Quad S N) (Kop : E₁ →L[ℂ] E₂), Φ.conj = Φ → Admissible hD RW 𝔔 Set.univ Φ → IsWalkExpansion K Φ Kop →
      (∀ f ∈ c₁.lieC, c₁.star f = f → Kop f ∈ c₂.lieC ∧ c₂.star (Kop f) = Kop f) →
      ∀ f ∈ c₁.lieC, HasSum (fun ι => K' ι Φ f) (Kop f)

/-! ### `lem:walk-expansion-product` -/

/-- Two walks are **linked** if the cube `□̃_m^{r_m+4}` of the last cube of the first and the cube `□̃'^{r'_0+4}_0` of
the first cube of the second have a point of `𝐁` in common; the cubes of the first followed by those of the second then
form a walk. -/
def RWalk.Linked (ω ω' : RWalk hD RW) : Prop :=
  ∃ y : WalkLocal.Bp S, y.1 ∈ enl ω.last.1 (ω.last.2 + 4) ∧ y.1 ∈ enl ω'.first.1 (ω'.first.2 + 4)

/-- `N'' = 5(R_W + 1)(2(2R_W + 10)L² + 1)⁴` (the count before `lem:walk-expansion-product`). -/
def countN2 (L RW : ℕ) : ℝ := 5 * (RW + 1) * (2 * (2 * RW + 10) * L ^ 2 + 1) ^ 4

variable (hD RW) in
/-- **`lem:walk-expansion-product`** (core l. 9780), with `c₁(α, δ)` and `r₁(α, δ)` of `lem:summation` for the walk
sequence (`27M` its separation product `RM_w`), in the setting of `def:parameter-operators`(i): the walk sequence has the
separation `27M/M_w ≥ 27(20 + 2R_W)L` (`M ≥ (20 + 2R_W)LM_w`), which the count `N''` uses (two enlarged cubes which meet
have scales differing by at most `2`). The composed walk of linked walks is the walk whose cubes are those of the first
followed by those of the second.
(i) For families `(K_ι)` and `(K'_{ι'})` on `𝔔` with `(B, p, δ)` and `(B', p', δ)`, `27M ≥ r₁(¼, δ)`,
`27δM ≥ 4|p'| log L`: `K_ιK'_{ι'} = 0` for the pairs which are not linked; the products of the linked pairs, with the
composed walks and the numbers `c₁(δ)L^{|p'|}b_ιb_{ι'}`, form a family with `(c₁(δ)L^{|p'|}N''BB', p + p', δ/2)`; and if
the families are expansions of `K`, `K'` at an admissible quadruple on `T^{(0)}`, this family is an expansion of
`KK'`.
(ii) For a family `(𝓡_ι)` with `(θ, 0, δ)` from a kind to itself, `27M ≥ r₁(½, δ/2)`, `c'N''θ ≤ ½`,
`c' = c₁(½, δ/2)`: the products `𝓡_{ι₁}⋯𝓡_{ιₙ}`, `n ≥ 1`, consecutive indices linked, with the composed walks and the
numbers `c'^{n-1}b_{ι₁}⋯b_{ιₙ}`, form a family with `(2θ, 0, δ/2)`; and if `(𝓡_ι)` is an expansion of `𝓡` at an
admissible quadruple on `T^{(0)}`, `I - 𝓡` is invertible there and the family is an expansion of `(I - 𝓡)⁻¹ - I`. -/
def WalkExpansionProductStatement : Prop :=
  28 ≤ S.L → 27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  let RM : ℝ := ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  -- (i)
  (∀ {E₁ E₂ E₃ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
      [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [FiniteDimensional ℂ E₁] [FiniteDimensional ℂ E₂]
      [FiniteDimensional ℂ E₃] (κ₁ : ObjKind (N := N) (S := S) E₁)
      (κ₂ : ObjKind (N := N) (S := S) E₂) (κ₃ : ObjKind (N := N) (S := S) E₃),
      κ₁.IsBlockNorm → κ₂.IsBlockNorm → κ₃.IsBlockNorm →
    ∀ (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (B B' : ℝ) (p p' : ℤ) (δ : ℝ) {I I' : Type}
      (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → E₂ →L[ℂ] E₃)
      (ω' : I' → RWalk hD RW) (b' : I' → ℝ) (K' : I' → Quad S N → E₁ →L[ℂ] E₂),
      IsWalkFamily G κ₂ κ₃ 𝔔 B p δ ω b K → IsWalkFamily G κ₁ κ₂ 𝔔 B' p' δ ω' b' K' → 0 < δ →
      (S.toContSeq).r1 (1 / 4) δ ≤ RM → 4 * |(p' : ℝ)| * Real.log S.L ≤ δ * RM →
    let c := (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs
    (∀ ι ι' Φ, Admissible hD RW 𝔔 ((ω ι).X ∪ (ω' ι').X) Φ → ¬ (ω ι).Linked (ω' ι') →
      (K ι Φ).comp (K' ι' Φ) = 0) ∧
    ∃ ω'' : {q : I × I' // (ω q.1).Linked (ω' q.2)} → RWalk hD RW,
      (∀ q, (ω'' q).cubes = (ω q.1.1).cubes ++ (ω' q.1.2).cubes) ∧
      IsWalkFamily G κ₁ κ₃ 𝔔 (c * countN2 S.L RW * B * B') (p + p') (δ / 2) ω''
        (fun q => c * b q.1.1 * b' q.1.2) (fun q Φ => (K q.1.1 Φ).comp (K' q.1.2 Φ)) ∧
      ∀ (Φ : Quad S N) (Kop : E₂ →L[ℂ] E₃) (Kop' : E₁ →L[ℂ] E₂), Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansion K Φ Kop → IsWalkExpansion K' Φ Kop' →
        IsWalkExpansion (fun (q : {q : I × I' // (ω q.1).Linked (ω' q.2)}) Φ => (K q.1.1 Φ).comp (K' q.1.2 Φ)) Φ
          (Kop.comp Kop')) ∧
  -- (ii)
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (κ : ObjKind (N := N) (S := S) E),
    κ.IsBlockNorm →
  ∀ (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (θ δ : ℝ) {I : Type}
    (ω : I → RWalk hD RW) (b : I → ℝ) (R : I → Quad S N → E →L[ℂ] E),
    IsWalkFamily G κ κ 𝔔 θ 0 δ ω b R → 0 < δ → (S.toContSeq).r1 (1 / 2) (δ / 2) ≤ RM →
  let c' := (S.toContSeq).c1 (1 / 2) (δ / 2)
  c' * countN2 S.L RW * θ ≤ 1 / 2 →
  let J := {l : List I // l ≠ [] ∧ l.IsChain fun ι ι' => (ω ι).Linked (ω ι')}
  let prod := fun (j : J) (Φ : Quad S N) =>
    j.1.foldr (fun ι T => (R ι Φ).comp T) (ContinuousLinearMap.id ℂ E)
  ∃ ω'' : J → RWalk hD RW,
    (∀ j, (ω'' j).cubes = (j.1.map fun ι => (ω ι).cubes).flatten) ∧
    IsWalkFamily G κ κ 𝔔 (2 * θ) 0 (δ / 2) ω'' (fun j => c' ^ (j.1.length - 1) * (j.1.map b).prod) prod ∧
    ∀ (Φ : Quad S N) (Rop : E →L[ℂ] E), Admissible hD RW 𝔔 Set.univ Φ → IsWalkExpansion R Φ Rop →
      ∃ Inv : E →L[ℂ] E, (ContinuousLinearMap.id ℂ E - Rop).comp Inv = ContinuousLinearMap.id ℂ E ∧
        Inv.comp (ContinuousLinearMap.id ℂ E - Rop) = ContinuousLinearMap.id ℂ E ∧
        IsWalkExpansion prod Φ (Inv - ContinuousLinearMap.id ℂ E)

/-! ### The kinds of objects: sources, fields, sources in divergence form -/

section Kinds

open SFBounds Transports SmallFieldBlocks

/-- The block `Δ(y)` of a point of `𝐁`. -/
abbrev blockOf (y : WalkLocal.Bp S) : Finset Fine := Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1

/-- The enlarged block `Δ̃(y)`: the sites at the `ℓ^∞`-distance less than `L^{j(y)}` (in units `a₀`) from `y`, the set of
the pairs of the Hölder modulus of the field norm `retainedBlockNorm`. -/
def blockTilde (y : WalkLocal.Bp S) : Set Fine := {x | Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1}

/-- **The local Hölder modulus `[F]_{β;y}`** (`eq:local-holder-norm`), formed with the transports of `U`: the supremum
of `(|x - x'|₁/a_j)^{-β}‖Ad_{U(γ)}F(x') - F(x)‖` over the pairs `x ≠ x'` of `Δ̃(y)`, the shortest paths `γ`, and the
components. -/
def localHolder {ι : Type*} (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (F : ι → Fine → Mat)
    (y : WalkLocal.Bp S) : ℝ :=
  sSup {t | ∃ j x x' γ, x ∈ blockTilde y ∧ x' ∈ blockTilde y ∧ x ≠ x' ∧ IsShortest x x' γ ∧
    t = ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y) ^ (-β) * ‖Ad (U.hol γ) (F j x') - F j x‖}

/-- `‖F‖_{∞,X}`: the supremum over the sites of `X` of the norm of the vector of the components. -/
def supSet {ι : Type*} [Fintype ι] (F : ι → Fine → Mat) (X : Set Fine) : ℝ :=
  sSup {t | ∃ x ∈ X, t = ‖fun i => F i x‖}

open Classical in
/-- **Sources** (`0`-forms) with the block norm `‖f‖_{∞,Δ(y)}` (`def:block-bounds`(i)). -/
def sourceKind : ObjKind (N := N) (S := S) (Fine → Mat) where
  blk _ f y := supSet (fun _ : Unit => f) (blockOf y : Set Fine)
  rest X f x := if x ∈ X then f x else 0
  act u f x := Ad (u x) (f x)

open Classical in
/-- **Fields** (`0`-forms) with the block norm `N_y(u)` of `def:block-bounds`(ii), formed at the configuration
(`WalkLocal.retainedBlockNorm`, the kind `field 1`). -/
def fieldKind (β : ℝ) : ObjKind (N := N) (S := S) (Fine → Mat) where
  blk U u y := WalkLocal.retainedBlockNorm U β (.field 1) (fun _ => u) y
  rest X f x := if x ∈ X then f x else 0
  act u f x := Ad (u x) (f x)

open Classical in
/-- **Sources in divergence form** (`def:divergence-kinds`(iv)): triples `(K', ψ', p')` with the block norm
`‖p'‖_{∞,Δ(y)} + a_j^{-1}(‖K'‖_{∞,Δ̃(y)} + [K']_{β;y} + ‖ψ'‖_{∞,Δ̃(y)} + [ψ']_{β;y})`, the moduli formed with the
transports of the configuration. -/
def divKind (β : ℝ) :
    ObjKind (N := N) (S := S)
      (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) where
  blk U s y := supSet s.2.2 (blockOf y : Set Fine) +
    (SequenceAverages.a0 S * WalkLocal.aB S y)⁻¹ *
      (supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y) +
        localHolder U β (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) y +
        supSet (fun _ : Unit => s.2.1) (blockTilde y) + localHolder U β (fun _ : Unit => s.2.1) y)
  rest X s := (fun μ ν x => if x ∈ X then s.1 μ ν x else 0, fun x => if x ∈ X then s.2.1 x else 0,
    fun μ x => if x ∈ X then s.2.2 μ x else 0)
  act u s := (fun μ ν x => Ad (u x) (s.1 μ ν x), fun x => Ad (u x) (s.2.1 x), fun μ x => Ad (u x) (s.2.2 μ x))

end Kinds

/-! ### `lem:scalar-walk-expansion` -/

section ScalarWalks

open WalkLocal SmallFieldDecay CompressedInverse

variable [NeZero N]

open Classical in
/-- **`lem:scalar-walk-expansion`** (core l. 9809), in the setting of `thm:walks` as formalised
(`retained_walk_series_and_holder_bounds`: the block size `M_w = L^{m_M}` of the walk sequence, the parameters `e`, `m'`
of its cubes, a wide Dirichlet domain), with `M_w ≥ 2N'C_w`. There are numbers `a_w`, `c_w`, `B_w`, `B''_w`, `C_w`,
`δ₀ > 0` (`L`, `G`, `β`) such that:
(i) the operators `G'_ω` of `eq:walk-term`, for the sequences `ω = (□₀, …, □ₙ)` of cubes of `𝒟` with consecutive
cubes meeting, with these sequences (radii `0`) as walks, form a family of walk terms on `𝔔_w`, from sources to fields,
with the constants `(2B_w, 1, δ₀/2)` and the numbers `B_w(C_wM_w^{-1})^{|ω|}`, which is an expansion of `G'` at every
admissible quadruple on `T^{(0)}` whose configuration is as in `thm:walks`;
(ii) for `μ ∈ [3]₀` the operators `k ↦ (0, G'^T_ωD^*_{𝐔,μ}k, 0)`, from sources to sources in divergence form, with the
reversed walks, form a family with the constants `(2B''_w, 0, δ₀/2)` and the numbers `B''_w(C_wM_w^{-1})^{|ω|}`, an
expansion of `k ↦ (0, G'D^*_{𝐔,μ}k, 0)` at the same quadruples.
Units: the operators of the formalisation of `thm:walks` are in the units of `T^{(0)}` (`a₀ = 1`); the block norms and
the spacing of (W1) are physical, so the terms are `a₀²G'_ω` and `a₀G'^T_ωD^*_μ` in lattice operators
(`G'_□ ∝ a₀²`, `K'(h) ∝ a₀^{-2}`, `D^* ∝ a₀^{-1}`). -/
def ScalarWalkExpansionStatement (G : GaugeGroup N) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 →
  ∃ (m₀ e₀ mw : ℕ) (aw cw Bw Bw'' Cw δ0 : ℝ), 0 < aw ∧ 0 < cw ∧ 0 ≤ Bw ∧ 0 ≤ Bw'' ∧ 0 < Cw ∧ 0 < δ0 ∧
  ∀ S : SeqDom, S.L = R₀.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (S.L : ℝ) + 3) ^ 4) * Cw ≤ (S.L : ℝ) ^ S.mM →
  ∀ (RW : ℕ) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD), SFBounds.WideDom S (S.ef ⁻¹' ΩD) →
  let 𝔔 := Qw (hM := hM) (hR := hR) (N := N) G cw
  let a0c : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  let Gloc := fun (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) =>
    cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)
  let Δ := fun U : Config N (SequenceAverages.N0 S) => DeltaS S.toDomSeq U (SFBounds.Wf S U)
  let Gp := fun U : Config N (SequenceAverages.N0 S) => a0c ^ 2 • cinv (piD (S.ef ⁻¹' ΩD)) (Δ U)
  let J := {w : Cube S hM hR × List (Cube S hM hR) // List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)}
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S ΩD aw Φ.U
  let Mw : ℝ := (S.L : ℝ) ^ S.mM
  -- (i) the walks of `G'`
  (∃ ω : J → RWalk hD RW, (∀ j, (ω j).cubes = (j.1.1 :: j.1.2).map fun q => (q, 0)) ∧
    let K := fun (j : J) (Φ : Quad S N) => LinearMap.toContinuousLinearMap
      (a0c ^ 2 • WalksG.walkTerm (Δ Φ.U) (hCDir (N := N) S hM hR hD) (Gloc Φ.U) j.1.1 j.1.2)
    IsWalkFamily G sourceKind (fieldKind β) 𝔔 (2 * Bw) 1 (δ0 / 2) ω (fun j => Bw * (Cw / Mw) ^ j.1.2.length) K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (LinearMap.toContinuousLinearMap (Gp Φ.U))) ∧
  -- (ii) the transposed walks
  ∀ μ : Fin 4, ∃ ω : J → RWalk hD RW, (∀ j, (ω j).cubes = ((j.1.1 :: j.1.2).map fun q => (q, 0)).reverse) ∧
    let T := fun (j : J) (Φ : Quad S N) => LinearMap.toContinuousLinearMap
      (a0c • scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2 * DbwL S Φ.U μ)
    let K := fun (j : J) (Φ : Quad S N) =>
      (0 : (Site (SequenceAverages.N0 S) → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        ((T j Φ).prod (0 : (Site (SequenceAverages.N0 S) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S)))
    IsWalkFamily G sourceKind (divKind β) 𝔔 (2 * Bw'') 0 (δ0 / 2) ω (fun j => Bw'' * (Cw / Mw) ^ j.1.2.length) K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ
      ((0 : (Site (SequenceAverages.N0 S) → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        ((LinearMap.toContinuousLinearMap (a0c⁻¹ • Gp Φ.U * DbwL S Φ.U μ)).prod
          (0 : (Site (SequenceAverages.N0 S) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S))))

end ScalarWalks

/-! ### `lem:walk-calculus` -/

/-- The composite `A₀K₀A₁K₁⋯K_{n-1}A_n` of maps `K_i : E_{i+1} → E_i` with maps `A_i : E_i → E_i` (the restrictions
`1_{Y_i}` or the identity). -/
def chainComp : (n : ℕ) → (E : Fin (n + 1) → Type) → [∀ i, NormedAddCommGroup (E i)] → [∀ i, NormedSpace ℂ (E i)] →
    (A : ∀ i : Fin (n + 1), E i →L[ℂ] E i) → (K : ∀ i : Fin n, E i.succ →L[ℂ] E i.castSucc) →
    E (Fin.last n) →L[ℂ] E 0
  | 0, _, _, _, A, _ => A 0
  | n + 1, E, _, _, A, K =>
    (A 0).comp ((K 0).comp (chainComp n (fun i => E i.succ) (fun i => A i.succ) (fun i => K i.succ)))

open Classical in
/-- The restriction `1_Y` keeps the block norms at the points of `Y` and kills the others (sources and data). -/
def ObjKind.RestrictsBlocks {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (κ : ObjKind (N := N) (S := S) E) :
    Prop :=
  ∀ U (Y : Set (WalkLocal.Bp S)) f y,
    κ.blk U (κ.rest (⋃ y' ∈ Y, (blockOf y' : Set Fine)) f) y = if y ∈ Y then κ.blk U f y else 0

/-- `y ∈ Y_l`, with `none` standing for all of `𝐁`. -/
def inOpt (o : Option (Set (WalkLocal.Bp S))) (y : WalkLocal.Bp S) : Prop := o.elim True fun Y => y ∈ Y

open Classical in
variable (hD RW) in
/-- **`lem:walk-calculus`** (core l. 9827), in the setting of `def:parameter-operators`(i), with `1_Y` the restriction to
the blocks of the points of `Y` (sources, data), given as a continuous linear map.
(i) For `r ≤ R_W`, `b ≥ 0`, `p`, `δ > 0`, and maps `𝒯_□` with (W2) for the walk `(□)` of the radius `r` and the block bound
`(b, p, δ)` in `□̃^{r+4}` at every admissible quadruple on `□̃^{r+9}`: the `𝒯_□`, `□ ∈ 𝒟`, with these walks form a family
with `(b, p, δ)`, an expansion of `Σ_□𝒯_□` at every admissible quadruple on `T^{(0)}`.
(ii) For `n ≥ 2`, `δ > 0`, `S ≥ 0`, `27M ≥ r₁(¼, δ)`, `27δM ≥ 4S log L`, families `(K^{(i)})` with `(B_i, p_i, δ)`,
`|p_i + ⋯ + p_n| ≤ S` (`2 ≤ i ≤ n`), and sets `Y_0, …, Y_n` (possibly depending on the sequence, `none` = all of `𝐁`)
applied to kinds on which `1_Y` acts blockwise: `K_ι = 1_{Y_0}K^{(1)}_{ι₁}1_{Y_1}⋯K^{(n)}_{ιₙ}1_{Y_n}` vanishes unless
consecutive indices are linked; the linked sequences, with the composed walks and the numbers
`(c₁(δ)L^S)^{n-1}Π b_{ι_i}`, form a family with `((c₁(δ)L^SN'')^{n-1}Π B_i, Σ p_i, δ/2)`; if `d(y, y') ≥ D` for
`y ∈ Y_i`, `y' ∈ Y_k` (`i < k`) for every linked sequence, the same with the numbers and the constant times
`e^{-δD/4}` and the rate `δ/4`; at a quadruple where the families are expansions of `K^{(i)}`, the family is an
expansion of the sum of the `K_ι`, which is `1_{Y_0}K^{(1)}⋯K^{(n)}1_{Y_n}` when the sets do not depend on `ι`. -/
def WalkCalculusStatement : Prop :=
  28 ≤ S.L →
  let RM : ℝ := ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  -- (i)
  (∀ (r : ℕ), r ≤ RW → ∀ {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
      [NormedSpace ℂ E₂] (κ₁ : ObjKind (N := N) (S := S) E₁) (κ₂ : ObjKind (N := N) (S := S) E₂)
      (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (b : ℝ) (p : ℤ) (δ : ℝ)
      (T : Cube S hM hR → Quad S N → E₁ →L[ℂ] E₂), 0 ≤ b → 0 < δ →
    (∀ q Φ Φ', Φ.EqOn Φ' (enl q (r + 9)) → T q Φ = T q Φ') →
    (∀ q (U : Config N (SequenceAverages.N0 S)) v, Admissible hD RW 𝔔 (enl q (r + 9)) (Quad.move U v) →
      AnalyticAt ℂ (fun v' => T q (Quad.move U v')) v) →
    (∀ q Φ (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, u x ∈ G.complexified) →
      Admissible hD RW 𝔔 (enl q (r + 9)) Φ →
      Admissible hD RW 𝔔 (enl q (r + 9)) (Φ.gauge u) → ∀ f, T q (Φ.gauge u) (κ₁.act u f) = κ₂.act u (T q Φ f)) →
    (∀ q Φ, Admissible hD RW 𝔔 (enl q (r + 9)) Φ → HasBlockBound κ₁ κ₂ Φ.U (T q Φ) (enl q (r + 4)) b p δ) →
    ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
      (∀ q, (ω q).cubes = [(q.1, r)]) ∧
      IsWalkFamily G κ₁ κ₂ 𝔔 b p δ ω (fun _ => b) (fun q => T q.1) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) => T q.1) Φ
          (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q), T q Φ)) ∧
  -- (ii)
  ∀ (n : ℕ), 2 ≤ n → ∀ (δ Sc : ℝ), 0 < δ → 0 ≤ Sc → (S.toContSeq).r1 (1 / 4) δ ≤ RM →
    4 * Sc * Real.log S.L ≤ δ * RM →
  ∀ {E : Fin (n + 1) → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    (κ : ∀ i, ObjKind (N := N) (S := S) (E i)) (Rst : ∀ i, Set Fine → E i →L[ℂ] E i),
    (∀ i X f, Rst i X f = (κ i).rest X f) →
  ∀ (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (B : Fin n → ℝ) (p : Fin n → ℤ) {I : Fin n → Type}
    (ω : ∀ i, I i → RWalk hD RW) (b : ∀ i, I i → ℝ) (K : ∀ i, I i → Quad S N → E i.succ →L[ℂ] E i.castSucc),
    (∀ i, IsWalkFamily G (κ i.succ) (κ i.castSucc) 𝔔 (B i) (p i) δ (ω i) (b i) (K i)) →
    (∀ i : Fin n, 1 ≤ i.1 → |((∑ j ∈ Finset.univ.filter (fun j : Fin n => i ≤ j), p j : ℤ) : ℝ)| ≤ Sc) →
  ∀ (Y : (∀ i, I i) → Fin (n + 1) → Option (Set (WalkLocal.Bp S))),
    (∀ ι l, (Y ι l).isSome → (κ l).RestrictsBlocks) →
  let A := fun (ι : ∀ i, I i) (l : Fin (n + 1)) =>
    match Y ι l with
    | none => ContinuousLinearMap.id ℂ (E l)
    | some Ys => Rst l (⋃ y ∈ Ys, (blockOf y : Set Fine))
  let Kc := fun (ι : ∀ i, I i) (Φ : Quad S N) => chainComp n E (A ι) (fun i => K i (ι i) Φ)
  let Linked := fun ι : ∀ i, I i => ∀ i j : Fin n, j.1 = i.1 + 1 → (ω i (ι i)).Linked (ω j (ι j))
  let J := {ι : ∀ i, I i // Linked ι}
  let c := (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc
  let numb := fun ι : ∀ i, I i => c ^ (n - 1) * ∏ i, b i (ι i)
  let Bc := (c * countN2 S.L RW) ^ (n - 1) * ∏ i, B i
  (∀ ι Φ, Admissible hD RW 𝔔 (⋃ i, (ω i (ι i)).X) Φ → ¬ Linked ι → Kc ι Φ = 0) ∧
  ∃ ω' : J → RWalk hD RW,
    (∀ ι, (ω' ι).cubes = (List.ofFn fun i => (ω i (ι.1 i)).cubes).flatten) ∧
    IsWalkFamily G (κ (Fin.last n)) (κ 0) 𝔔 Bc (∑ i, p i) (δ / 2) ω' (fun ι => numb ι.1) (fun ι => Kc ι.1) ∧
    (∀ (i k : Fin (n + 1)) (D : ℝ), i < k → 0 ≤ D →
      (∀ ι : J, ∀ y y', inOpt (Y ι.1 i) y → inOpt (Y ι.1 k) y' → D ≤ S.dF y.1 y'.1) →
      IsWalkFamily G (κ (Fin.last n)) (κ 0) 𝔔 (Real.exp (-(δ * D / 4)) * Bc) (∑ i, p i) (δ / 4) ω'
        (fun ι => Real.exp (-(δ * D / 4)) * numb ι.1) (fun ι => Kc ι.1)) ∧
    ∀ (Φ : Quad S N) (Kop : ∀ i : Fin n, E i.succ →L[ℂ] E i.castSucc), Admissible hD RW 𝔔 Set.univ Φ →
      (∀ i, IsWalkExpansion (K i) Φ (Kop i)) →
      (∀ f, Summable fun ι : J => Kc ι.1 Φ f) ∧
      ((∀ ι ι' l, Y ι l = Y ι' l) → ∀ ι₀ : ∀ i, I i,
        IsWalkExpansion (fun (ι : J) => Kc ι.1) Φ (chainComp n E (A ι₀) Kop))

/-! ### `lem:local-inverse` -/

open Classical in
/-- **`lem:local-inverse`** (core l. 9887), on the positive bonds of the layers of a sequence of domains: operators on
the functions on a finite set `S` of these bonds with values in a finite-dimensional Hilbert space (the core's `𝔤^c`
with `‖·‖₂`), given by their kernels `𝒯[c, c']`, with the weighted distance `d(c₋, c'₋)` of the first ends, the
constants `c₁(α, δ)` and `r₁(α, δ)` of `lem:summation`, and every point the first end of at most `n_b` bonds of `S`.
(i) `‖𝒮[c, c']‖ ≤ εe^{-δ'd(c₋, c'₋)}` ⇒ for every `y_⋆` and `0 ≤ θ ≤ δ'/2` the operator with the entries
`e^{θ(ρ(c) - ρ(c'))}𝒮[c, c']`, `ρ(c) = d(c₋, y_⋆)`, has the norm at most `n_bc₁(½, δ')ε`.
(ii) For `θ₀ ∈ (0, δ'/2]`, `𝒯 = 𝒯₀ + 𝒯₁` with (a), (b) of `lem:kernel-inverse` for `𝒯₀` (`δ`, `κ`, `γ`) and (c) for `𝒯₁`
(`θ₀`, `γ/8`), `S_□ ⊂ S` and `E` on the functions on `S_□` with `‖E[c, c']‖ ≤ εe^{-δ'd}`, `n_bc₁(½, δ')ε ≤ γ/8`:
`F = 1_{S_□}𝒯1_{S_□} - E` is invertible on the functions on `S_□`, and `‖F^{-1}[c, c']‖ ≤ (2/γ)e^{-θd(c₋, c'₋)}` with
`θ = min{θ₀, δ/2, γδ/(6κn_bc₁(½, δ/2))}`. The core's `γδ/(24κc₁(½, δ/2))` is the case `n_b = 4`: there every point of
`𝐁` is the first end of at most four bonds of `𝐁₁` (core l. 3578); here the first end is the block centre of the initial
point (`layerInitialCenter`), which may be the first end of more bonds, and the sums `Σ_{c'}e^{-δd(c₋, c'₋)/4}` of
`lem:kernel-inverse` are at most `n_bc₁(½, δ/2)`. -/
def LocalInverseStatement : Prop :=
  ∀ (S : SeqDom) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (Sb : Finset (SequenceIndex.LBond S)) (nb : ℕ), 1 ≤ nb →
    (∀ y : WalkLocal.Bp S, (Sb.filter fun c => WalkLocal.layerInitialCenter c = y).card ≤ nb) →
  ∀ δ δ' κ γ ε : ℝ, 0 < δ → δ ≤ 1 → 0 < δ' → δ' ≤ 1 → 1 ≤ κ → 0 < γ → γ ≤ 1 → 0 ≤ ε →
    (S.toContSeq).r1 (1 / 2) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    (S.toContSeq).r1 (1 / 2) δ' ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
  let d := fun c c' : Sb => WalkLocal.dB S (WalkLocal.layerInitialCenter c.1) (WalkLocal.layerInitialCenter c'.1)
  let ρ := fun (y : WalkLocal.Bp S) (c : Sb) => WalkLocal.dB S (WalkLocal.layerInitialCenter c.1) y
  let c₁' := (S.toContSeq).c1 (1 / 2) δ'
  -- (i)
  (∀ Sk : Sb → Sb → (V →L[ℂ] V), (∀ c c', ‖Sk c c'‖ ≤ ε * Real.exp (-(δ' * d c c'))) →
    ∀ (y : WalkLocal.Bp S) (θ : ℝ), 0 ≤ θ → θ ≤ δ' / 2 → OpBound (conjKer θ (ρ y) Sk) (nb * c₁' * ε)) ∧
  -- (ii)
  ∀ θ₀ : ℝ, 0 < θ₀ → θ₀ ≤ δ' / 2 → ∀ (T0 T1 : Sb → Sb → (V →L[ℂ] V)),
    (∀ c c', ‖T0 c c'‖ ≤ κ * Real.exp (-(δ * d c c'))) →
    (∀ μ : L2 Sb V, γ * ‖μ‖ ^ 2 ≤ RCLike.re (inner ℂ μ (kerApply T0 μ))) →
    (∀ (y : WalkLocal.Bp S) (θ : ℝ), 0 ≤ θ → θ ≤ θ₀ → OpBound (conjKer θ (ρ y) T1) (γ / 8)) →
  ∀ (Ssq : Finset Sb) (E : Ssq → Ssq → (V →L[ℂ] V)), (∀ c c', ‖E c c'‖ ≤ ε * Real.exp (-(δ' * d c c'))) →
    nb * c₁' * ε ≤ γ / 8 →
  let F := compress Ssq T0 + (compress Ssq T1 - E)
  let θ := min θ₀ (min (δ / 2) (γ * δ / (6 * κ * (nb * (S.toContSeq).c1 (1 / 2) (δ / 2)))))
  Function.Bijective (kerLin F) ∧
    ∀ (c c' : Ssq) (u : L2 Ssq V) (w : V), kerApply F u = CoreLean.single c' w →
      ‖u.ofLp c‖ ≤ 2 / γ * Real.exp (-(θ * d c c')) * ‖w‖

/-! ### `lem:sup-walks` -/

section SupWalks

open WalkLocal SmallFieldDecay CompressedInverse

variable [NeZero N]

open Classical in
/-- **Data on `𝐁`** carried to the site functions (values at the points of `𝐁`, as `Qd`/`Qsd` of the walk
formalisation), with the block norm `‖μ(y)‖` (`def:block-bounds`(iii)). -/
def pointDataKind : ObjKind (N := N) (S := S) (Fine → Mat) where
  blk _ μ y := ‖μ y.1‖
  rest X f x := if x ∈ X then f x else 0
  act u f x := Ad (u x) (f x)

/-- The operator `𝒟` of `lem:sup-walks` in lattice units: the identity (`none`), `D_{𝐔,μ}` (`some (false, μ)`) or
`D^*_{𝐔,μ}` (`some (true, μ)`). -/
def diffSel (U : Config N (SequenceAverages.N0 S)) : Option (Bool × Fin 4) → Module.End ℂ (Fine → Mat)
  | none => 1
  | some (false, μ) => DfwM U μ
  | some (true, μ) => DbwM U μ

open Classical in
/-- **`lem:sup-walks`** (core l. 9906), in the setting of `lem:scalar-walk-expansion` (as `ScalarWalkExpansionStatement`).
For `𝒟, 𝒟'` the identity or a difference `D_{𝐔,μ}`, `D^*_{𝐔,μ}`, `p_𝒟 = 2` for the identity and `1` otherwise, the
operators `𝒟G'_ω` (walks `ω`) and `G'^T_ω𝒟'` (reversed walks) are families from sources to sources with the constants
`(48C_nB_sf, p, δ_sf/2)` and the numbers `24C_nB_sf(C_wM_w^{-1})^{|ω|}`, expansions of `𝒟G'` and `G'𝒟'` at the
admissible quadruples on `T^{(0)}` as in `thm:walks`; the same, with the constants and the numbers multiplied by `2`
for each average, for these terms followed on the left by `Q'` (into data) and/or on the right by `Q'^*` (from data),
expansions of the operators formed in the same way. Units: lattice operators with the factors `a₀²` (`𝒟` the
identity) or `a₀` (a difference). -/
def SupWalksStatement (G : GaugeGroup N) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L →
  ∃ (m₀ e₀ mw : ℕ) (aw cw Cn Bsf Cw δsf : ℝ), 0 < aw ∧ 0 < cw ∧ 0 < Cn ∧ 0 < Bsf ∧ 0 < Cw ∧ 0 < δsf ∧
  ∀ S : SeqDom, S.L = R₀.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (S.L : ℝ) + 3) ^ 4) * Cw ≤ (S.L : ℝ) ^ S.mM →
  ∀ (RW : ℕ) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD), SFBounds.WideDom S (S.ef ⁻¹' ΩD) →
  let 𝔔 := Qw (hM := hM) (hR := hR) (N := N) G cw
  let a0c : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  let Gloc := fun (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) =>
    cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)
  let Δ := fun U : Config N (SequenceAverages.N0 S) => DeltaS S.toDomSeq U (SFBounds.Wf S U)
  let Glat := fun U : Config N (SequenceAverages.N0 S) => cinv (piD (S.ef ⁻¹' ΩD)) (Δ U)
  let J := {w : Cube S hM hR × List (Cube S hM hR) // List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)}
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S ΩD aw Φ.U
  let Mw : ℝ := (S.L : ℝ) ^ S.mM
  ∀ (𝒟 : Option (Bool × Fin 4)) (lQ rQ : Bool),
  let p : ℤ := if 𝒟 = none then 2 else 1
  let fac : ℂ := if 𝒟 = none then a0c ^ 2 else a0c
  let Lq := fun U : Config N (SequenceAverages.N0 S) => if lQ then Qd S U else 1
  let Rq := fun U : Config N (SequenceAverages.N0 S) => if rQ then Qsd S U else 1
  let κi := if rQ then pointDataKind (N := N) (S := S) else sourceKind
  let κo := if lQ then pointDataKind (N := N) (S := S) else sourceKind
  let m : ℝ := 2 ^ (lQ.toNat + rQ.toNat)
  -- `𝒟G'_ω`
  (∃ ω : J → RWalk hD RW, (∀ j, (ω j).cubes = (j.1.1 :: j.1.2).map fun q => (q, 0)) ∧
    let K := fun (j : J) (Φ : Quad S N) => LinearMap.toContinuousLinearMap
      (fac • (Lq Φ.U * diffSel Φ.U 𝒟 *
        WalksG.walkTerm (Δ Φ.U) (hCDir (N := N) S hM hR hD) (Gloc Φ.U) j.1.1 j.1.2 * Rq Φ.U))
    IsWalkFamily G κi κo 𝔔 (m * (48 * Cn * Bsf)) p (δsf / 2) ω (fun j => m * (24 * Cn * Bsf) * (Cw / Mw) ^ j.1.2.length)
      K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ
      (LinearMap.toContinuousLinearMap (fac • (Lq Φ.U * diffSel Φ.U 𝒟 * Glat Φ.U * Rq Φ.U)))) ∧
  -- `G'^T_ω𝒟'`
  ∃ ω : J → RWalk hD RW, (∀ j, (ω j).cubes = ((j.1.1 :: j.1.2).map fun q => (q, 0)).reverse) ∧
    let K := fun (j : J) (Φ : Quad S N) => LinearMap.toContinuousLinearMap
      (fac • (Lq Φ.U * scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2 * diffSel Φ.U 𝒟 * Rq Φ.U))
    IsWalkFamily G κi κo 𝔔 (m * (48 * Cn * Bsf)) p (δsf / 2) ω (fun j => m * (24 * Cn * Bsf) * (Cw / Mw) ^ j.1.2.length)
      K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ
      (LinearMap.toContinuousLinearMap (fac • (Lq Φ.U * Glat Φ.U * diffSel Φ.U 𝒟 * Rq Φ.U)))

end SupWalks

/-! ### `lem:parametrix-walks` -/

section Parametrix

open WalkLocal

variable [NeZero N]

open Classical in
/-- **The restriction `1_S`** of the data on the layers to a set `S` of positive bonds of the layers. -/
def restrBonds (Sb : Set (SequenceIndex.LBond S)) :
    (SequenceIndex.LBond S → Mat) →L[ℂ] (SequenceIndex.LBond S → Mat) :=
  LinearMap.toContinuousLinearMap (LinearMap.pi fun c => if c ∈ Sb then LinearMap.proj c else 0)

open Classical in
/-- **The entry `𝒜[c, c']`** of an operator on the data: `Z ↦ (𝒜δ_{c'}Z)(c)`. -/
def entry (A : (SequenceIndex.LBond S → Mat) →L[ℂ] (SequenceIndex.LBond S → Mat)) (c c' : SequenceIndex.LBond S)
    (Z : Mat) : Mat :=
  A (Pi.single c' Z) c

/-- The first end `c₋` of a bond of the layers, as a fine site. -/
abbrev cm (c : SequenceIndex.LBond S) : Fine := BlockFormDirichlet.LayerBump.initialFine S c

open Classical in
variable (hD RW) in
/-- **`lem:parametrix-walks`** (core l. 9851), in the setting of `def:parameter-operators`(i), with the data on a set `S`
of positive bonds of the layers (`dataKind`, the functions vanishing off `S`), `a_c = a_{j(c₋)}`, `C_h ≥ 1` the
constant of `lem:partition-of-unity`. Hypotheses (a)–(c) with `q`, `δ ∈ (0, 1]`, `θ ∈ (0, δ/2]`, `A, C_Γ > 0`, `τ ≥ 0`,
`r_* ≤ R_W`, `x ∈ ℂ`; `Γ_□` enters with its defining identities (`F_□Γ_□ = Γ_□F_□ = 1_{S_□}`, `Γ_□ = Γ_□1_{S_□}`,
`F_□ = 1_{S_□}(x + Σ_{ι ∈ I_□}𝒜_ι)1_{S_□}`) at the admissible quadruples on `□̃^{r_*+9}`. With
`θ_Θ = 8c₁(¼, θ)L^{|q|}N''C_ΓAC_hL((δM_w)^{-1} + τ)`, the separation `27M/M_w ≥ 27(20 + 2R_W)L` of the count `N''`, and
the conditions on `M` and `c₁(½, θ/4)N''θ_Θ ≤ ½`. The core's factor `4` (l. 9872) is the number of bonds of `𝐁₁` with a
given first end when a bond of `Γ_j` has both ends in `Γ_j` (def:bonds(v)); the bonds of the layers here
(`IsLayerBond`) include those of `T^{(j)}` entering `Ω_j`, whose first end lies in `Γ_{j-1}`, so a point is the first
end of at most eight of them (`retained_background_start`), and passing from the entries to the block norms costs `8`:
(i) the terms `-[𝒜_ι, h̄_□]Γ_□h̄_□` and, for `ι ∉ I_□`, `-h̄_□1_{S_□}𝒜_ι1_{S_□}Γ_□h̄_□`, for the pairs with `□̃^{r_*+4}`
meeting the last enlarged cube of `ω(ι)`, with the walk `ω(ι)` followed by `(□, r_*)`, form a family `(Θ_κ)` with
`(θ_Θ, 0, θ/2)`;
(ii) the terms `h̄_□Γ_□h̄_□Θ_{κ₁}⋯Θ_{κₙ}` (`n ≥ 0`, consecutive indices linked) form a family with
`(C_Γ(1 + c₁(¼, θ/4)), -q, θ/8)`;
(iii) at an admissible quadruple on `T^{(0)}` where `(𝒜_ι)` is an expansion of `𝒜`, `x + 𝒜` is invertible on the
functions on `S` and the family of (ii) is an expansion of its inverse. -/
def ParametrixWalksStatement : Prop :=
  28 ≤ S.L → 27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  let RM : ℝ := ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let E := SequenceIndex.LBond S → Mat
  ∀ (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (Sb : Set (SequenceIndex.LBond S)) (q : ℤ)
    (δ θ A CΓ τ Ch : ℝ) (rs : ℕ) (x : ℂ), 0 < δ → δ ≤ 1 → 0 < θ → θ ≤ δ / 2 → 0 < A → 0 < CΓ → 0 ≤ τ → 1 ≤ Ch →
    rs ≤ RW →
  ∀ {I : Type} (ω : I → RWalk hD RW) (b : I → ℝ) (Aι : I → Quad S N → E →L[ℂ] E),
    -- (a)
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 A q δ ω b Aι →
    (∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ c c' Z,
      ‖entry (Aι ι Φ) c c' Z‖ ≤ b ι * vectorBlockSpacing S (cm c) ^ q *
        Real.exp (-(δ * (ω ι).dist (cm c) (cm c'))) * ‖Z‖) →
  -- (b)
  ∀ (Ssq : Cube S hM hR → Set (SequenceIndex.LBond S)) (Isq : Cube S hM hR → Set I)
    (hbar : Cube S hM hR → SequenceIndex.LBond S → ℝ),
    (∀ sq, Ssq sq ⊆ Sb ∧ ∀ c ∈ Ssq sq, cm c ∈ enl sq (rs + 4)) →
    (∀ sq c, 0 ≤ hbar sq c ∧ hbar sq c ≤ 1 ∧ (c ∈ Sb → c ∉ Ssq sq → hbar sq c = 0)) →
    (∀ c ∈ Sb, ∑ sq ∈ Finset.univ.filter (fun sq => (toDomainsDirichlet S hM hR hD).InD sq), hbar sq c ^ 2 = 1) →
    (∀ sq c c', |hbar sq c - hbar sq c'| ≤ Ch * S.L * S.dF (cm c) (cm c') / (S.L : ℝ) ^ S.mM) →
    (∀ sq ι, ι ∉ Isq sq → ∀ Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ c c' Z,
      ‖entry ((restrBonds (Ssq sq)).comp ((Aι ι Φ).comp (restrBonds (Ssq sq)))) c c' Z‖ ≤
        τ * b ι * vectorBlockSpacing S (cm c) ^ q * Real.exp (-(δ / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖) →
  -- (c)
  let hOp := fun sq : Cube S hM hR => LinearMap.toContinuousLinearMap
    (LinearMap.pi fun c => ((hbar sq c : ℝ) : ℂ) • (LinearMap.proj c : E →ₗ[ℂ] Mat))
  ∀ (Γ : Cube S hM hR → Quad S N → E →L[ℂ] E),
    (∀ sq Φ, Admissible hD RW 𝔔 (enl sq (rs + 9)) Φ →
      let F := (restrBonds (Ssq sq)).comp ((x • ContinuousLinearMap.id ℂ E +
        ∑' ι : Isq sq, Aι ι.1 Φ).comp (restrBonds (Ssq sq)))
      F.comp (Γ sq Φ) = restrBonds (Ssq sq) ∧ (Γ sq Φ).comp F = restrBonds (Ssq sq) ∧
      Γ sq Φ = (Γ sq Φ).comp (restrBonds (Ssq sq))) →
  let D := {sq : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD sq}
  ∀ (ω₁ : D → RWalk hD RW), (∀ sq, (ω₁ sq).cubes = [(sq.1, rs)]) →
    (∃ b₁ : D → ℝ, IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CΓ (-q) θ ω₁ b₁
      (fun sq Φ => (hOp sq.1).comp ((Γ sq.1 Φ).comp (hOp sq.1)))) →
    (∃ b₂ : D → ℝ, IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CΓ (-q) θ ω₁ b₂
      (fun sq Φ => (Γ sq.1 Φ).comp (hOp sq.1))) →
  let θΘ := 8 * (S.toContSeq).c1 (1 / 4) θ * (S.L : ℝ) ^ q.natAbs * countN2 S.L RW * CΓ * A * Ch * S.L *
    ((δ * (S.L : ℝ) ^ S.mM)⁻¹ + τ)
  (∀ k : ℕ, k ≤ 3 → (S.toContSeq).r1 (1 / 4) (θ / 2 ^ k) ≤ RM ∧ (S.toContSeq).r1 (1 / 2) (θ / 2 ^ k) ≤ RM ∧
    4 * |(q : ℝ)| * Real.log S.L ≤ θ / 2 ^ k * RM) →
  (S.toContSeq).c1 (1 / 2) (θ / 4) * countN2 S.L RW * θΘ ≤ 1 / 2 →
  -- (i)
  let K := {k : I × D × Bool // (enl k.2.1.1 (rs + 4) ∩ enl (ω k.1).last.1 ((ω k.1).last.2 + 4)).Nonempty ∧
    (k.2.2 = true → k.1 ∉ Isq k.2.1.1)}
  let Θ := fun (k : K) (Φ : Quad S N) =>
    if k.1.2.2 then -((hOp k.1.2.1.1).comp ((restrBonds (Ssq k.1.2.1.1)).comp ((Aι k.1.1 Φ).comp
      ((restrBonds (Ssq k.1.2.1.1)).comp ((Γ k.1.2.1.1 Φ).comp (hOp k.1.2.1.1))))))
    else -(((Aι k.1.1 Φ).comp (hOp k.1.2.1.1) - (hOp k.1.2.1.1).comp (Aι k.1.1 Φ)).comp
      ((Γ k.1.2.1.1 Φ).comp (hOp k.1.2.1.1)))
  ∃ ωΘ : K → RWalk hD RW, (∀ k, (ωΘ k).cubes = (ω k.1.1).cubes ++ [(k.1.2.1.1, rs)]) ∧
    (∃ bΘ : K → ℝ, IsWalkFamily G (dataKind S) (dataKind S) 𝔔 θΘ 0 (θ / 2) ωΘ bΘ Θ) ∧
  -- (ii)
  let P := {w : D × List K // (w.2.head?.elim True fun k => (ω₁ w.1).Linked (ωΘ k)) ∧
    w.2.IsChain fun k k' => (ωΘ k).Linked (ωΘ k')}
  let Pt := fun (w : P) (Φ : Quad S N) =>
    ((hOp w.1.1.1).comp ((Γ w.1.1.1 Φ).comp (hOp w.1.1.1))).comp
      (w.1.2.foldr (fun k T => (Θ k Φ).comp T) (ContinuousLinearMap.id ℂ E))
  ∃ ωP : P → RWalk hD RW,
    (∀ w, (ωP w).cubes = (ω₁ w.1.1).cubes ++ (w.1.2.map fun k => (ωΘ k).cubes).flatten) ∧
    (∃ bP : P → ℝ, IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (CΓ * (1 + (S.toContSeq).c1 (1 / 4) (θ / 4))) (-q)
      (θ / 8) ωP bP Pt) ∧
  -- (iii)
  ∀ (Φ : Quad S N) (Aop : E →L[ℂ] E), Admissible hD RW 𝔔 Set.univ Φ → IsWalkExpansion Aι Φ Aop →
    ∃ Inv : E →L[ℂ] E,
      ((restrBonds Sb).comp ((x • ContinuousLinearMap.id ℂ E + Aop).comp (restrBonds Sb))).comp Inv =
        restrBonds Sb ∧
      Inv.comp ((restrBonds Sb).comp ((x • ContinuousLinearMap.id ℂ E + Aop).comp (restrBonds Sb))) =
        restrBonds Sb ∧
      Inv = (restrBonds Sb).comp (Inv.comp (restrBonds Sb)) ∧
      IsWalkExpansion Pt Φ Inv

end Parametrix

/-! ### `lem:scalar-block-inverse-walks`, `lem:g-walks`, `thm:walk-structure` -/

section WalkStructure

open WalkLocal

variable [NeZero N]

open Classical in
/-- **Sources** (`1`-forms) with the block norm `‖f‖_{∞,Δ(y)}` (`WalkLocal.retainedBlockNorm`, the kind `source 4`). -/
def sourceKind1 : ObjKind (N := N) (S := S) (Form1 N (SequenceAverages.N0 S)) where
  blk U f y := WalkLocal.retainedBlockNorm U 0 (.source 4) f y
  rest X f μ x := if x ∈ X then f μ x else 0
  act u f μ x := Ad (u x) (f μ x)

open Classical in
/-- **Fields** (`1`-forms) with the block norm `N_y` (`WalkLocal.retainedBlockNorm`, the kind `field 4`). -/
def fieldKind1 (β : ℝ) : ObjKind (N := N) (S := S) (Form1 N (SequenceAverages.N0 S)) where
  blk U u y := WalkLocal.retainedBlockNorm U β (.field 4) u y
  rest X f μ x := if x ∈ X then f μ x else 0
  act u f μ x := Ad (u x) (f μ x)

/-- The setting of `thm:walks` as formalised (`retained_walk_series_and_holder_bounds`), with the thresholds `m₀`,
`e₀`, `m_w` and a lower bound `M⋆` for `M_w = L^{m_M}`. -/
def WalkSetting (R₀ : SeqDom) (m₀ e₀ mw : ℕ) (Mst : ℝ) (S : SeqDom) (e m' : ℕ) : Prop :=
  S.L = R₀.L ∧ 10 * S.L ^ S.mM < S.L ^ S.mT ∧ 2 ≤ e ∧ m₀ ≤ m' ∧ e₀ ≤ e ∧ mw ≤ S.mM ∧
    21 * R₀.L ≤ S.L ^ (e - m') ∧
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) ∧
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧ Mst ≤ (S.L : ℝ) ^ S.mM

open Classical in
/-- **`lem:scalar-block-inverse-walks`**, **`lem:g-walks`** and **`thm:walk-structure`** (core l. 9916, 9945, 9986), in
the setting of `lem:scalar-walk-expansion`, with `M_w` above a number `M⋆` (`L`, `G`, `β`) — the form in which the core
states that `c₁N''θ_C ≤ ½` and `c₁(¼, 2^{-11}δ)N''θ_G ≤ ½` hold (`θ_G` being the sum of the constants of the twelve
families of the proof of `lem:g-walks`). There are families of walk terms on `𝔔_w` (walks of the block size `M_w`):
for `(Q'G'²Q'^*)^{-1}`, as maps of data, with the constants `(2B_sf, -4, 2^{-8}δ_sf)`, and for `G`, from sources to
fields, with `(2B_w, 1, 2^{-12}δ_sf)`, `B_sf ≤ B_w`; so also with `(B'_w, -4, δ₀/4)` and `(B'_w, 1, δ₀/4)`,
`B'_w = 2B_w`, `δ₀/4 = 2^{-17}δ_sf` (`cor:propagators`); expansions of `(Q'G'²Q'^*)^{-1}` (`blockSiteInverse`) and `G`
(`GsD`, `𝖺 = 1`) at every admissible quadruple on `T^{(0)}` whose configuration is as in `thm:walks`. The operators
are the physical ones of the formalisation (`Gp`, `DeltaAD` with `a₀`). -/
def WalkStructureStatement (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 →
  ∃ (m₀ e₀ mw : ℕ) (Mst aw cw Bsf Bw δsf : ℝ), 0 < aw ∧ 0 < cw ∧ 0 < Bsf ∧ Bsf ≤ Bw ∧ 0 < δsf ∧
  ∀ S : SeqDom, ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
    WalkSetting R₀ m₀ e₀ mw Mst S e m' →
  ∀ (RW : ℕ) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD), SFBounds.WideDom S (S.ef ⁻¹' ΩD) →
  let 𝔔 := Qw (hM := hM) (hR := hR) (N := N) G cw
  let D := S.ef ⁻¹' ΩD
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S ΩD aw Φ.U
  let Cinv := fun U : Config N (SequenceAverages.N0 S) => LinearMap.toContinuousLinearMap (blockSiteInverse hG S D U)
  let Gv := fun U : Config N (SequenceAverages.N0 S) => LinearMap.toContinuousLinearMap
    (SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (PairConcrete.aC_ne S))
  -- `lem:scalar-block-inverse-walks`
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ)
      (K : I → Quad S N → (Site (SequenceAverages.N0 S) → Mat) →L[ℂ] (Site (SequenceAverages.N0 S) → Mat)),
    IsWalkFamily G pointDataKind pointDataKind 𝔔 (2 * Bsf) (-4) (δsf / 2 ^ 8) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (Cinv Φ.U)) ∧
  -- `lem:g-walks`
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ)
      (K : I → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S)),
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (2 * Bw) 1 (δsf / 2 ^ 12) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (Gv Φ.U)) ∧
  -- `thm:walk-structure`
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ)
      (K : I → Quad S N → (Site (SequenceAverages.N0 S) → Mat) →L[ℂ] (Site (SequenceAverages.N0 S) → Mat)),
    IsWalkFamily G pointDataKind pointDataKind 𝔔 (2 * Bw) (-4) (δsf / 2 ^ 17) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (Cinv Φ.U)) ∧
  ∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ)
      (K : I → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S)),
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (2 * Bw) 1 (δsf / 2 ^ 17) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (Gv Φ.U)

end WalkStructure

/-! ### `lem:one-cube` -/

open Classical in
variable (hD RW) in
/-- **`lem:one-cube`** (core l. 10013), in the setting of `def:parameter-operators`(i), for every rate `δ₀ > 0` (the proof
uses no other property of it): for maps `𝒯_□` with (W2) for the walk `(□)` and, at every quadruple of `𝔔(□, 0)`, block
norms of `𝒯_□f` vanishing off `□`, `𝒯_□f` depending on `f` on `□` only, and
`[𝒯_□f]_y ≤ b a_j^p sup_{y' ∈ 𝐁 ∩ □}[f]_{y'}` for `y ∈ 𝐁 ∩ □` (`□ ∈ 𝒟_j`, `□ = □̃^0`): the `𝒯_□` with the walks `(□)`
form a family with `(L^{|p|}e^{2LM_wδ₀}b, p, δ₀/4)`; if the supremum runs only over `|y - y'|_∞ ≤ 2La_j`, with
`(L^{|p|}e^{2L²δ₀}b, p, δ₀/4)`. -/
def OneCubeStatement : Prop :=
  28 ≤ S.L →
  ∀ {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (κ₁ : ObjKind (N := N) (S := S) E₁) (κ₂ : ObjKind (N := N) (S := S) E₂), κ₁.IsBlockNorm →
  ∀ (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (b δ₀ : ℝ) (p : ℤ)
    (T : Cube S hM hR → Quad S N → E₁ →L[ℂ] E₂), 0 ≤ b → 0 < δ₀ →
  let aj := fun q : Cube S hM hR => SequenceAverages.a0 S * (S.L : ℝ) ^ (q.1 : ℕ)
  -- (W2) for the walk `(□)`
  (∀ q Φ Φ', Φ.EqOn Φ' (enl q 9) → T q Φ = T q Φ') →
  (∀ q (U : Config N (SequenceAverages.N0 S)) v, Admissible hD RW 𝔔 (enl q 9) (Quad.move U v) →
    AnalyticAt ℂ (fun v' => T q (Quad.move U v')) v) →
  (∀ q Φ (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, u x ∈ G.complexified) →
    Admissible hD RW 𝔔 (enl q 9) Φ →
    Admissible hD RW 𝔔 (enl q 9) (Φ.gauge u) → ∀ f, T q (Φ.gauge u) (κ₁.act u f) = κ₂.act u (T q Φ f)) →
  -- supports
  (∀ q Φ, Φ ∈ 𝔔 q 0 → (∀ f (y : WalkLocal.Bp S), y.1 ∉ enl q 0 → κ₂.blk Φ.U (T q Φ f) y = 0) ∧
    ∀ f, T q Φ f = T q Φ (κ₁.rest (enl q 0) f)) →
  let D := {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}
  ∀ ω : D → RWalk hD RW, (∀ q, (ω q).cubes = [(q.1, 0)]) →
  -- `eq:one-cube`
  ((∀ q Φ, Φ ∈ 𝔔 q 0 → ∀ f (y : WalkLocal.Bp S), y.1 ∈ enl q 0 →
      κ₂.blk Φ.U (T q Φ f) y ≤ b * aj q ^ p * sSup {t | ∃ y' : WalkLocal.Bp S, y'.1 ∈ enl q 0 ∧ t = κ₁.blk Φ.U f y'}) →
    IsWalkFamily G κ₁ κ₂ 𝔔 ((S.L : ℝ) ^ p.natAbs * Real.exp (2 * S.L * (S.L : ℝ) ^ S.mM * δ₀) * b) p (δ₀ / 4) ω
      (fun _ => (S.L : ℝ) ^ p.natAbs * Real.exp (2 * S.L * (S.L : ℝ) ^ S.mM * δ₀) * b) (fun q => T q.1)) ∧
  -- the variant with the supremum over `|y - y'|_∞ ≤ 2La_j`
  ((∀ q Φ, Φ ∈ 𝔔 q 0 → ∀ f (y : WalkLocal.Bp S), y.1 ∈ enl q 0 →
      κ₂.blk Φ.U (T q Φ f) y ≤ b * aj q ^ p * sSup {t | ∃ y' : WalkLocal.Bp S, y'.1 ∈ enl q 0 ∧
        (Blocks.dinf y.1 y'.1 : ℝ) ≤ 2 * S.L * (S.L : ℝ) ^ (q.1 : ℕ) ∧ t = κ₁.blk Φ.U f y'}) →
    IsWalkFamily G κ₁ κ₂ 𝔔 ((S.L : ℝ) ^ p.natAbs * Real.exp (2 * (S.L : ℝ) ^ 2 * δ₀) * b) p (δ₀ / 4) ω
      (fun _ => (S.L : ℝ) ^ p.natAbs * Real.exp (2 * (S.L : ℝ) ^ 2 * δ₀) * b) (fun q => T q.1))

/-! ### `lem:local-units` -/

section LocalUnits

open WalkLocal SequenceOperators SequenceAverages ConcretePairing SFBounds

variable [NeZero N]

/-- `D^*_𝐔` on `2`-forms as a linear map: `(D^*_𝐔F)_μ = Σ_{ν ≠ μ} D^*_{𝐔,ν}F_{νμ}` (`Differences.Ds2`), the
component `D^*_{𝐔,ν}` being `Ds1L ∘ single ν`. -/
def Ds2Lin (a : ℂ) (U : Config N (SequenceAverages.N0 S)) :
    Form2 N (SequenceAverages.N0 S) →ₗ[ℂ] Form1 N (SequenceAverages.N0 S) :=
  LinearMap.pi fun μ => ∑ ν, if ν ≠ μ then
    (Ds1L a U ∘ₗ LinearMap.single ℂ (fun _ : Fin 4 => Site (SequenceAverages.N0 S) → Mat) ν) ∘ₗ
      (LinearMap.proj μ ∘ₗ LinearMap.proj ν) else 0

/-- **`f_𝔰 = D^*_𝐔K' + D_𝐔ψ' + p'`** of a source in divergence form (`def:divergence-kinds`(iv)), physical units. -/
def fSource (U : Config N (SequenceAverages.N0 S)) :
    (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) →ₗ[ℂ]
      Form1 N (SequenceAverages.N0 S) :=
  Ds2Lin (PairConcrete.aC S) U ∘ₗ LinearMap.fst ℂ _ _ +
    D0L (PairConcrete.aC S) U ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ +
    LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _

/-- **The unit `𝒰_□𝔰 = h_□G_□h_□f_𝔰`** (`lem:local-units`(iii)), `G_□ = vectorCubeGreen`. -/
def unitU {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) {G : GaugeGroup N} (hG : G.LieInput)
    (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) :
    (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) →ₗ[ℂ]
      Form1 N (SequenceAverages.N0 S) :=
  HL (hWDir S hM hR hD q) ∘ₗ vectorCubeGreen hM hR hme heM hD hG U q ∘ₗ HL (hWDir S hM hR hD q) ∘ₗ fSource U

omit [NeZero N] in
/-- **The values of a `1`-form at the bonds of `D`** (`0` at the other bonds): the restriction by which the core takes
the values of `K(h)A` "at the bonds of the domain" (`lem:vector-commutator`, l. 2814). -/
def restrictBondsL (D : Set (Site (SequenceAverages.N0 S))) : Module.End ℂ (Form1 N (SequenceAverages.N0 S)) where
  toFun A μ := (bondsOf D μ).indicator (A μ)
  map_add' A B := by
    funext μ x
    by_cases hx : x ∈ bondsOf D μ <;> simp [hx]
  map_smul' c A := by
    funext μ x
    by_cases hx : x ∈ bondsOf D μ <;> simp [hx]

/-- **The unit `𝒱_□𝔰 = K(h_□)G_□h_□f_𝔰 - h_□D_𝐔P_□D^*_𝐔G_□h_□f_𝔰`** (`lem:local-units`(iii)), `K(h) = [h, Asop]`,
`D_𝐔P_□D^*_𝐔 = vectorCubeProjectionPart`, its values taken at the bonds of the Dirichlet domain `Ω_D` (the operator
`Δ(𝐔) + DD^* + Q^*𝖺Q` "is applied to such forms on `T^{(0)}`, and its values are taken at the bonds of the domain",
`lem:vector-commutator`, l. 2814). -/
def unitV {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) {G : GaugeGroup N} (hG : G.LieInput)
    (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) :
    (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) →ₗ[ℂ]
      Form1 N (SequenceAverages.N0 S) :=
  restrictBondsL (S.ef ⁻¹' ΩD) ∘ₗ
    ((HL (hWDir S hM hR hD q) * WalkLocal.Asop S hG U - WalkLocal.Asop S hG U * HL (hWDir S hM hR hD q)) -
        HL (hWDir S hM hR hD q) * vectorCubeProjectionPart hM hR hme heM hD hG U q) ∘ₗ
      vectorCubeGreen hM hR hme heM hD hG U q ∘ₗ HL (hWDir S hM hR hD q) ∘ₗ fSource U

/-- **An expansion into walks on the inputs supported in a set** (`def:walk-expansion` (W4) for the objects of the
Dirichlet problem on `X = Ω_D`, where `Σ_□h_□² = 1`): `K = Σ_ιK_ι` on the inputs `f` with `1_Xf = f`. -/
def IsWalkExpansionOn {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] (κ₁ : ObjKind (N := N) (S := S) E₁) (X : Set Fine) {I : Type*}
    (K : I → Quad S N → E₁ →L[ℂ] E₂) (Φ : Quad S N) (Kop : E₁ →L[ℂ] E₂) : Prop :=
  ∀ f, κ₁.rest X f = f → HasSum (fun ι => K ι Φ f) (Kop f)

open Classical in
/-- **`lem:local-units`** (core l. 10025), in the setting of `thm:walks` as formalised (`WalkSetting`, its thresholds
standing for `M₀ ≥ M₀^⋆`, `R₀M₀ ≥ max{ϱ₀^⋆, ϱ_c}`, `M_w ≥ ϱ_s`), with `ℓ_𝕋 ≥ 16` and a wide Dirichlet domain
(`def:walk-cubes`(i), wide in the sense of l. 1865: `IsWide`): for every rate `δ₀ > 0` (in the application the rate
of `thm:walks`, fixed by `L` and `G`) there are `c_cube`, `c_w`, `C_lf`, and for every block size `M_w = L^{m_M}` a
number `C_u ≥ C_lf` (the core's `C_u` contains the factor
`e^{2LM_wδ₀}` of the one-cube bound over `□`, l. 10055), such that
(i) `𝔔_u` (`Qu c_cube`) is a family of local domains with `𝔔_u(□) ⊂ 𝔔_w(□)`;
(ii) `D_𝐔h²_□`, `D^*_𝐔h²_□` (fields to sources), `Q'h²_□`, `Qh²_□` (fields to data), `Q'^*h²_□`, `Q^*h̄²_□` (data to
sources), `h̄_□(c) = h_□(c₋)`, with the walks `(□)`, form families on `𝔔_u` with `(C_lf, p, δ₀/4)`,
`p = 0, 0, 1, 1, 0, 0`, expansions of `D_𝐔`, `D^*_𝐔`, `Q'`, `Q`, `Q'^*`, `Q^*` at every admissible quadruple on
`T^{(0)}`, on the inputs supported in `Ω_D` (the objects of the Dirichlet problem; `Σ_□h_□² = 1` on `Ω_D` only);
(iii) `𝒰_□𝔰 = h_□G_□h_□f_𝔰` (to fields) and `𝒱_□𝔰 = K(h_□)G_□h_□f_𝔰 - h_□D_𝐔P_□D^*_𝐔G_□h_□f_𝔰` (to sources), with the
operators `G_□` (`vectorCubeGreen`) and `D_𝐔P_□D^*_𝐔` (`vectorCubeProjectionPart`) of the local sequence of `□` and
`K(h) = [h, Δ(𝐔) + DD^* + Q^*𝖺Q]`, form families with `(C_u, 1, δ₀/4)` and `(C_u, 0, δ₀/4)`. -/
def LocalUnitsStatement (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 → ∀ δ₀ : ℝ, 0 < δ₀ →
  ∃ (m₀ e₀ mw : ℕ) (Mst ccube cw Clf : ℝ), 0 < ccube ∧ 0 < cw ∧ 0 ≤ Clf ∧
  ∀ mM : ℕ, ∃ Cu : ℝ, Clf ≤ Cu ∧
  ∀ S : SeqDom, S.mM = mM →
  ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
    WalkSetting R₀ m₀ e₀ mw Mst S e m' → 16 ≤ ellT S.L S.mT →
  ∀ (RW : ℕ) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD), S.IsWide ΩD →
  let 𝔔 := Qu (hM := hM) (hR := hR) (N := N) G ccube
  let D := {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}
  let h := fun q : Cube S hM hR => hWDir S hM hR hD q
  let h2 := fun q : Cube S hM hR => fun x => h q x ^ 2
  let hbar2 := fun (q : Cube S hM hR) (c : SequenceIndex.LBond S) =>
    (((h q (BlockFormDirichlet.LayerBump.initialFine S c)) ^ 2 : ℝ) : ℂ)
  let a := PairConcrete.aC S
  let inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop := fun _ => True
  let lg : (Matrix (Fin N) (Fin N) ℂ)ˣ → Mat := fun W => LogM (W : Mat)
  let clm := fun {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (f : X →ₗ[ℂ] Y) => LinearMap.toContinuousLinearMap f
  -- (i)
  (IsLocalDomains G 𝔔 ∧ ∀ q, 𝔔 q 0 ⊆ Qw (hM := hM) (hR := hR) (N := N) G cw q 0) ∧
  -- (ii) the local factors
  (∀ ω : D → RWalk hD RW, (∀ q, (ω q).cubes = [(q.1, 0)]) →
    (∃ b : D → ℝ, IsWalkFamily G (fieldKind β) sourceKind1 𝔔 Clf 0 (δ₀ / 4) ω b
        (fun q Φ => clm (D0L a Φ.U ∘ₗ hmulL (h2 q.1))) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansionOn (fieldKind β) (S.ef ⁻¹' ΩD) (fun (q : D) Φ => clm (D0L a Φ.U ∘ₗ hmulL (h2 q.1))) Φ
          (clm (D0L a Φ.U))) ∧
    (∃ b : D → ℝ, IsWalkFamily G (fieldKind1 β) sourceKind 𝔔 Clf 0 (δ₀ / 4) ω b
        (fun q Φ => clm (Ds1L a Φ.U ∘ₗ HL (h2 q.1))) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansionOn (fieldKind1 β) (S.ef ⁻¹' ΩD) (fun (q : D) Φ => clm (Ds1L a Φ.U ∘ₗ HL (h2 q.1))) Φ
          (clm (Ds1L a Φ.U))) ∧
    (∃ b : D → ℝ, IsWalkFamily G (fieldKind β) pointDataKind 𝔔 Clf 1 (δ₀ / 4) ω b
        (fun q Φ => clm (Qd S Φ.U * hmulL (h2 q.1))) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansionOn (fieldKind β) (S.ef ⁻¹' ΩD) (fun (q : D) Φ => clm (Qd S Φ.U * hmulL (h2 q.1))) Φ
          (clm (Qd S Φ.U))) ∧
    (∃ b : D → ℝ, IsWalkFamily G (fieldKind1 β) (dataKind S) 𝔔 Clf 1 (δ₀ / 4) ω b
        (fun q Φ => clm (Qseq S inN lg Φ.U ∘ₗ HL (h2 q.1))) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansionOn (fieldKind1 β) (S.ef ⁻¹' ΩD) (fun (q : D) Φ => clm (Qseq S inN lg Φ.U ∘ₗ HL (h2 q.1))) Φ
          (clm (Qseq S inN lg Φ.U))) ∧
    (∃ b : D → ℝ, IsWalkFamily G pointDataKind sourceKind 𝔔 Clf 0 (δ₀ / 4) ω b
        (fun q Φ => clm (Qsd S Φ.U * hmulL (h2 q.1))) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansionOn pointDataKind (S.ef ⁻¹' ΩD) (fun (q : D) Φ => clm (Qsd S Φ.U * hmulL (h2 q.1))) Φ
          (clm (Qsd S Φ.U))) ∧
    (∃ b : D → ℝ, IsWalkFamily G (dataKind S) sourceKind1 𝔔 Clf 0 (δ₀ / 4) ω b
        (fun q Φ => clm (QseqStar S inN lg Φ.U ∘ₗ mulW (hbar2 q.1))) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansionOn (dataKind S) (S.ef ⁻¹' ΩD) (fun (q : D) Φ => clm (QseqStar S inN lg Φ.U ∘ₗ mulW (hbar2 q.1)))
          Φ (clm (QseqStar S inN lg Φ.U)))) ∧
  -- (iii) the units
  ∀ ω : D → RWalk hD RW, (∀ q, (ω q).cubes = [(q.1, 0)]) →
  let Uq := fun (q : D) (Φ : Quad S N) => clm (unitU (hD := hD) hme heM hG q.1 Φ.U)
  let Vq := fun (q : D) (Φ : Quad S N) => clm (unitV (hD := hD) hme heM hG q.1 Φ.U)
  (∃ b : D → ℝ, IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 Cu 1 (δ₀ / 4) ω b Uq) ∧
  ∃ b : D → ℝ, IsWalkFamily G (divKind β) sourceKind1 𝔔 Cu 0 (δ₀ / 4) ω b Vq

end LocalUnits

/-! ### `lem:projection-walks` -/

section ProjectionWalks

variable [NeZero N]

/-- The linked pairs of walks of two families. -/
abbrev LinkedW {I I' : Type} (ω : I → RWalk hD RW) (ω' : I' → RWalk hD RW) (ι : I) (ι' : I') : Prop :=
  (ω ι).Linked (ω' ι')

open Classical in
variable (hD RW) in
/-- **`lem:projection-walks`** (core l. 10056), for any families of walk terms on `𝔔` (in the application `𝔔_u`) with the
constants of `lem:scalar-walk-expansion` (`G'`, sources to fields, `(B_G, 1, δ₀/4)`), `thm:walk-structure` (`C`, data to
data, `(B_C, -4, δ₀/4)`) and `lem:local-units`(ii) (`Q'h²`, `Q'^*h²`, `D_𝐔h²`, `D^*_𝐔h²`, with `(B_{Q'}, 1, δ₀/4)`,
`(B_{Q'^*}, 0, δ₀/4)`, `(B_D, 0, δ₀/4)`, `(B_{D^*}, 0, δ₀/4)`): the products of the terms for the linked indices, with
the composed walks, in the order of `P = G'Q'^*CQ'G'` and `D_𝐔PD^*_𝐔`, form families from sources to fields
(`0`-forms) with `(C_P, -1, (½)⁴δ₀/4)` and from fields to sources (`1`-forms) with `(C_{DPD}, -1, (½)⁶δ₀/4)`, the
constants being those of six applications of `lem:walk-expansion-product`(i) from the right (`p' = 1, 2, -2, -2, 0, -1`,
the `i`-th at the rate `(½)^{i-1}δ₀/4`); at a quadruple on `T^{(0)}` where the factors are expansions of `G'`, `Q'`,
`C`, `Q'^*`, `D_𝐔`, `D^*_𝐔`, they are expansions of `P` and `D_𝐔PD^*_𝐔`. (The core's `C_P` is the larger of the two
constants.) -/
def ProjectionWalksStatement : Prop :=
  28 ≤ S.L →
  let RM : ℝ := ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let F0 := Site (SequenceAverages.N0 S) → Mat
  let F1 := Form1 N (SequenceAverages.N0 S)
  ∀ (β δ₀ : ℝ), 0 < δ₀ →
    (∀ k : ℕ, k ≤ 5 → (S.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ (k + 2)) ≤ RM ∧
      8 * Real.log S.L ≤ δ₀ / 2 ^ (k + 2) * RM) →
  ∀ (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (BG BQ BC BQs BD BDs : ℝ)
    {IG IQ IC IQs ID IDs : Type}
    (ωG : IG → RWalk hD RW) (bG : IG → ℝ) (KG : IG → Quad S N → F0 →L[ℂ] F0)
    (ωQ : IQ → RWalk hD RW) (bQ : IQ → ℝ) (KQ : IQ → Quad S N → F0 →L[ℂ] F0)
    (ωC : IC → RWalk hD RW) (bC : IC → ℝ) (KC : IC → Quad S N → F0 →L[ℂ] F0)
    (ωQs : IQs → RWalk hD RW) (bQs : IQs → ℝ) (KQs : IQs → Quad S N → F0 →L[ℂ] F0)
    (ωD : ID → RWalk hD RW) (bD : ID → ℝ) (KD : ID → Quad S N → F0 →L[ℂ] F1)
    (ωDs : IDs → RWalk hD RW) (bDs : IDs → ℝ) (KDs : IDs → Quad S N → F1 →L[ℂ] F0),
    IsWalkFamily G sourceKind (fieldKind β) 𝔔 BG 1 (δ₀ / 4) ωG bG KG →
    IsWalkFamily G (fieldKind β) pointDataKind 𝔔 BQ 1 (δ₀ / 4) ωQ bQ KQ →
    IsWalkFamily G pointDataKind pointDataKind 𝔔 BC (-4) (δ₀ / 4) ωC bC KC →
    IsWalkFamily G pointDataKind sourceKind 𝔔 BQs 0 (δ₀ / 4) ωQs bQs KQs →
    IsWalkFamily G (fieldKind β) sourceKind1 𝔔 BD 0 (δ₀ / 4) ωD bD KD →
    IsWalkFamily G (fieldKind1 β) sourceKind 𝔔 BDs 0 (δ₀ / 4) ωDs bDs KDs →
  let c := fun k : ℕ => (S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ (k + 2)) * countN2 S.L RW
  let CP := c 3 * S.L ^ 2 * BG * (c 2 * S.L ^ 2 * BQs * (c 1 * S.L ^ 2 * BC * (c 0 * S.L * BQ * BG)))
  let CDPD := c 5 * S.L * BD * (c 4 * CP * BDs)
  -- the linked index tuples
  let JP := {t : IG × IQs × IC × IQ × IG // LinkedW ωG ωQs t.1 t.2.1 ∧ LinkedW ωQs ωC t.2.1 t.2.2.1 ∧
    LinkedW ωC ωQ t.2.2.1 t.2.2.2.1 ∧ LinkedW ωQ ωG t.2.2.2.1 t.2.2.2.2}
  let KP := fun (t : JP) (Φ : Quad S N) => (KG t.1.1 Φ).comp ((KQs t.1.2.1 Φ).comp ((KC t.1.2.2.1 Φ).comp
    ((KQ t.1.2.2.2.1 Φ).comp (KG t.1.2.2.2.2 Φ))))
  let JD := {t : ID × JP × IDs // (ωD t.1).Linked (ωG t.2.1.1.1) ∧ (ωG t.2.1.1.2.2.2.2).Linked (ωDs t.2.2)}
  let KDPD := fun (t : JD) (Φ : Quad S N) => (KD t.1.1 Φ).comp ((KP t.1.2.1 Φ).comp (KDs t.1.2.2 Φ))
  (∃ ωP : JP → RWalk hD RW,
    (∀ t, (ωP t).cubes = (ωG t.1.1).cubes ++ (ωQs t.1.2.1).cubes ++ (ωC t.1.2.2.1).cubes ++
      (ωQ t.1.2.2.2.1).cubes ++ (ωG t.1.2.2.2.2).cubes) ∧
    ∃ bP : JP → ℝ, IsWalkFamily G sourceKind (fieldKind β) 𝔔 CP (-1) (δ₀ / 2 ^ 6) ωP bP KP) ∧
  (∃ ωDPD : JD → RWalk hD RW,
    (∀ t, (ωDPD t).cubes = (ωD t.1.1).cubes ++ (ωG t.1.2.1.1.1).cubes ++ (ωQs t.1.2.1.1.2.1).cubes ++
      (ωC t.1.2.1.1.2.2.1).cubes ++ (ωQ t.1.2.1.1.2.2.2.1).cubes ++ (ωG t.1.2.1.1.2.2.2.2).cubes ++
      (ωDs t.1.2.2).cubes) ∧
    ∃ bD' : JD → ℝ, IsWalkFamily G (fieldKind1 β) sourceKind1 𝔔 CDPD (-1) (δ₀ / 2 ^ 8) ωDPD bD' KDPD) ∧
  ∀ (Φ : Quad S N) (G' Q' C Q's : F0 →L[ℂ] F0) (D : F0 →L[ℂ] F1) (Ds : F1 →L[ℂ] F0),
    Admissible hD RW 𝔔 Set.univ Φ →
    IsWalkExpansion KG Φ G' → IsWalkExpansion KQ Φ Q' → IsWalkExpansion KC Φ C → IsWalkExpansion KQs Φ Q's →
    IsWalkExpansion KD Φ D → IsWalkExpansion KDs Φ Ds →
    IsWalkExpansion KP Φ (G'.comp (Q's.comp (C.comp (Q'.comp G')))) ∧
    IsWalkExpansion KDPD Φ (D.comp ((G'.comp (Q's.comp (C.comp (Q'.comp G')))).comp Ds))

end ProjectionWalks

/-! ### `lem:divergence-walks` -/

section DivergenceWalks

open WalkLocal SequenceOperators SFBounds

variable [NeZero N]

open Classical in
variable (hD RW) in
/-- **`lem:divergence-walks`** (core l. 10072), for any families of walk terms on `𝔔` (in the application `𝔔_u`) with
the constants of `thm:walk-structure` (`G`, `(B_W, 1, δ₀/4)`), `lem:projection-walks` (`D_𝐔PD^*_𝐔`,
`(C_{DPD}, -1, (½)⁶δ₀/4)`) and `lem:local-units`(iii) (`𝒰_□`, `(C_u, 1, δ₀/4)`; `𝒱_□`, `(C_u, 0, δ₀/4)`): the operators
`𝒰_□`, `W_ω𝒱_□`, `W_ω𝒫_ι𝒰_□` for the linked indices, with the composed walks, form a family from sources in divergence
form to fields with `(C_G, 1, (½)⁸δ₀/4)`, `C_G = C_u + c₁(δ₀/4)N''B_WC_u + c₁(δ₀/2⁹)N''B_W·c₁(δ₀/2⁸)LN''C_{DPD}C_u` (the
union of the three families of the proof, `lem:walk-expansion-product`(i)); where the inputs are expansions of `G`,
`D_𝐔PD^*_𝐔`, `Σ_□𝒰_□`, `Σ_□𝒱_□`, it is an expansion of `Σ𝒰 + GΣ𝒱 + G D_𝐔PD^*_𝐔 Σ𝒰`, which is `𝔰 ↦ Gf_𝔰` by
`eq:divergence-walks` (`DivergenceIdentityStatement`). -/
def DivergenceWalksStatement : Prop :=
  28 ≤ S.L →
  let RM : ℝ := ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let F1 := Form1 N (SequenceAverages.N0 S)
  let E3 := Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
  ∀ (β δ₀ : ℝ), 0 < δ₀ →
    (∀ δ ∈ ({δ₀ / 4, δ₀ / 2 ^ 8, δ₀ / 2 ^ 9} : Set ℝ),
      (S.toContSeq).r1 (1 / 4) δ ≤ RM ∧ 4 * Real.log S.L ≤ δ * RM) →
  ∀ (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (BW CDPD Cu : ℝ) {IW IP IU IV : Type}
    (ωW : IW → RWalk hD RW) (bW : IW → ℝ) (KW : IW → Quad S N → F1 →L[ℂ] F1)
    (ωP : IP → RWalk hD RW) (bP : IP → ℝ) (KP : IP → Quad S N → F1 →L[ℂ] F1)
    (ωU : IU → RWalk hD RW) (bU : IU → ℝ) (KU : IU → Quad S N → E3 →L[ℂ] F1)
    (ωV : IV → RWalk hD RW) (bV : IV → ℝ) (KV : IV → Quad S N → E3 →L[ℂ] F1),
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 BW 1 (δ₀ / 4) ωW bW KW →
    IsWalkFamily G (fieldKind1 β) sourceKind1 𝔔 CDPD (-1) (δ₀ / 2 ^ 8) ωP bP KP →
    IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 Cu 1 (δ₀ / 4) ωU bU KU →
    IsWalkFamily G (divKind β) sourceKind1 𝔔 Cu 0 (δ₀ / 4) ωV bV KV →
  let c := fun δ : ℝ => (S.toContSeq).c1 (1 / 4) δ * countN2 S.L RW
  let CG := Cu + c (δ₀ / 4) * BW * Cu + c (δ₀ / 2 ^ 9) * BW * (c (δ₀ / 2 ^ 8) * S.L * CDPD * Cu)
  let JV := {t : IW × IV // (ωW t.1).Linked (ωV t.2)}
  let JPU := {t : IW × IP × IU // (ωW t.1).Linked (ωP t.2.1) ∧ (ωP t.2.1).Linked (ωU t.2.2)}
  let K : IU ⊕ JV ⊕ JPU → Quad S N → E3 →L[ℂ] F1 :=
    Sum.elim (fun u Φ => KU u Φ) (Sum.elim (fun t Φ => (KW t.1.1 Φ).comp (KV t.1.2 Φ))
      (fun t Φ => (KW t.1.1 Φ).comp ((KP t.1.2.1 Φ).comp (KU t.1.2.2 Φ))))
  let cubes : IU ⊕ JV ⊕ JPU → List (Cube S hM hR × ℕ) :=
    Sum.elim (fun u => (ωU u).cubes) (Sum.elim (fun t => (ωW t.1.1).cubes ++ (ωV t.1.2).cubes)
      (fun t => (ωW t.1.1).cubes ++ (ωP t.1.2.1).cubes ++ (ωU t.1.2.2).cubes))
  ∃ ω'' : IU ⊕ JV ⊕ JPU → RWalk hD RW, (∀ i, (ω'' i).cubes = cubes i) ∧
    (∃ b : IU ⊕ JV ⊕ JPU → ℝ, IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 CG 1 (δ₀ / 2 ^ 10) ω'' b K) ∧
    ∀ (Φ : Quad S N) (Gop Pop : F1 →L[ℂ] F1) (Uop Vop : E3 →L[ℂ] F1), Admissible hD RW 𝔔 Set.univ Φ →
      IsWalkExpansion KW Φ Gop → IsWalkExpansion KP Φ Pop → IsWalkExpansion KU Φ Uop →
      IsWalkExpansion KV Φ Vop → IsWalkExpansion K Φ (Uop + Gop.comp Vop + Gop.comp (Pop.comp Uop))

open Classical in
/-- **`eq:divergence-walks`** (proof of `lem:divergence-walks`, from `thm:walks`(i), (ii)): at every quadruple on `T^{(0)}`
admissible for `𝔔_u` whose configuration is as in `thm:walks`,
`Gf_𝔰 = Σ_□𝒰_□𝔰 + GΣ_□𝒱_□𝔰 + G D_𝐔PD^*_𝐔Σ_□𝒰_□𝔰`, with the operators of the formalisation (`G = GsD`,
`P = PsD`, the operators of the Dirichlet domain, `𝖺 = 1`), in the setting of `LocalUnitsStatement`. -/
def DivergenceIdentityStatement (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L →
  ∃ (m₀ e₀ mw : ℕ) (Mst ccube aw : ℝ), 0 < ccube ∧ 0 < aw ∧
  ∀ S : SeqDom, ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
    WalkSetting R₀ m₀ e₀ mw Mst S e m' →
  ∀ (RW : ℕ) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD), SFBounds.WideDom S (S.ef ⁻¹' ΩD) →
  let D := S.ef ⁻¹' ΩD
  let inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop := fun _ => True
  let lg : (Matrix (Fin N) (Fin N) ℂ)ˣ → Mat := fun W => LogM (W : Mat)
  ∀ Φ : Quad S N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G ccube) Set.univ Φ →
    WalkConfig G S ΩD aw Φ.U →
  let Gv := GsD S hG inN lg Φ.U 1 D (PairConcrete.aC_ne S)
  let DPD := D0L (PairConcrete.aC S) Φ.U ∘ₗ PsD S hG inN lg Φ.U 1 D ∘ₗ Ds1L (PairConcrete.aC S) Φ.U
  let sumU := ∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
    unitU (hD := hD) hme heM hG q Φ.U
  let sumV := ∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
    unitV (hD := hD) hme heM hG q Φ.U
  ∀ s, Gv (fSource Φ.U s) = sumU s + Gv (sumV s) + Gv (DPD (sumU s))

end DivergenceWalks

/-! ### `lem:transposed-walks` -/

section TransposedWalks

open WalkLocal SmallFieldDecay CompressedInverse SequenceOperators

variable [NeZero N]

open Classical in
/-- **Fields with their Laplacian** (`def:divergence-kinds`(v)): `0`-forms with the block norm
`N^Δ_y(u) = N_y(u) + a_j‖Δ_𝐔u‖_{∞,Δ(y)}`, `Δ_𝐔 = Σ_μD^*_{𝐔,μ}D_{𝐔,μ}`. -/
def fieldLapKind (β : ℝ) : ObjKind (N := N) (S := S) (Fine → Mat) where
  blk U u y := WalkLocal.retainedBlockNorm U β (.field 1) (fun _ => u) y +
    SequenceAverages.a0 S * WalkLocal.aB S y * supSet (fun _ : Unit => Lap (PairConcrete.aC S) U u) (blockOf y : Set Fine)
  rest X f x := if x ∈ X then f x else 0
  act u f x := Ad (u x) (f x)

open Classical in
/-- **`lem:transposed-walks`** (core l. 10099), in the setting of `lem:scalar-walk-expansion` (as
`ScalarWalkExpansionStatement`), with `M_w ≥ 2N'_𝒟C_t`, `C_t ≥ 1` (`L`, `G`, `β`):
(i) the terms `G'_ω` form a family on `𝔔_w` from sources to fields with their Laplacians with `(C_t, 1, δ₀/2)`, an
expansion of `G'`;
(ii) `k ↦ (0, G'^T_ωk, 0)`, reversed walks, from sources to sources in divergence form, `(C_t, 1, δ₀/2)`, an expansion
of `k ↦ (0, G'k, 0)`;
(iii) `F_□Δ_𝐔f = h²_□f + E'_□f - F_□Q'^*𝖺Q'f` (`eq:transposed-laplacian`) at the quadruples of `𝔔_w(□)`, with
`F_□ = h_□G'_□h_□`, `E'_□ = h_□G'_□K'(h_□)`, `K'(h) = [h, Δ'_𝖺]`; and `(0, f, 0) ↦ (0, G'^T_ωΔ_𝐔f, 0)`, reversed walks,
from the sources in divergence form with only the `0`-form component to such sources, `(C_t, 0, δ₀/2)`, an expansion
of `(0, f, 0) ↦ (0, G'Δ_𝐔f, 0)`. Units as in `ScalarWalkExpansionStatement` (`G'_□ ∝ a₀²`, `Δ ∝ a₀^{-2}`). -/
def TransposedWalksStatement (G : GaugeGroup N) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 →
  ∃ (m₀ e₀ mw : ℕ) (aw cw Ct δ0 : ℝ), 0 < aw ∧ 0 < cw ∧ 1 ≤ Ct ∧ 0 < δ0 ∧
  ∀ S : SeqDom, S.L = R₀.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM),
    WalkSetting R₀ m₀ e₀ mw 0 S e m' →
    2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (S.L : ℝ) + 3) ^ 4) * Ct ≤ (S.L : ℝ) ^ S.mM →
  ∀ (RW : ℕ) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD), SFBounds.WideDom S (S.ef ⁻¹' ΩD) →
  let 𝔔 := Qw (hM := hM) (hR := hR) (N := N) G cw
  let a0c : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  let Gloc := fun (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) =>
    cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)
  let Δ := fun U : Config N (SequenceAverages.N0 S) => DeltaS S.toDomSeq U (SFBounds.Wf S U)
  let Glat := fun U : Config N (SequenceAverages.N0 S) => cinv (piD (S.ef ⁻¹' ΩD)) (Δ U)
  let H := hCDir (N := N) S hM hR hD
  let J := {w : Cube S hM hR × List (Cube S hM hR) // List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)}
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S ΩD aw Φ.U
  let F0 := Site (SequenceAverages.N0 S) → Mat
  let E3 := Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
  let emb := fun T : F0 →L[ℂ] F0 =>
    (0 : F0 →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod (T.prod (0 : F0 →L[ℂ] Form1 N (SequenceAverages.N0 S)))
  let psi : E3 →L[ℂ] F0 := ContinuousLinearMap.fst ℂ _ _ ∘L ContinuousLinearMap.snd ℂ _ _
  let LapC := fun U : Config N (SequenceAverages.N0 S) => LinearMap.toContinuousLinearMap (LapM U)
  -- (i)
  (∃ ω : J → RWalk hD RW, (∀ j, (ω j).cubes = (j.1.1 :: j.1.2).map fun q => (q, 0)) ∧
    let K := fun (j : J) (Φ : Quad S N) => LinearMap.toContinuousLinearMap
      (a0c ^ 2 • WalksG.walkTerm (Δ Φ.U) H (Gloc Φ.U) j.1.1 j.1.2)
    (∃ b : J → ℝ, IsWalkFamily G sourceKind (fieldLapKind β) 𝔔 Ct 1 (δ0 / 2) ω b K) ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (LinearMap.toContinuousLinearMap (a0c ^ 2 • Glat Φ.U))) ∧
  -- (ii)
  (∃ ω : J → RWalk hD RW, (∀ j, (ω j).cubes = ((j.1.1 :: j.1.2).map fun q => (q, 0)).reverse) ∧
    let K := fun (j : J) (Φ : Quad S N) => emb (LinearMap.toContinuousLinearMap
      (a0c ^ 2 • scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2))
    (∃ b : J → ℝ, IsWalkFamily G sourceKind (divKind β) 𝔔 Ct 1 (δ0 / 2) ω b K) ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (emb (LinearMap.toContinuousLinearMap (a0c ^ 2 • Glat Φ.U)))) ∧
  -- (iii)
  (∀ q Φ, (toDomainsDirichlet S hM hR hD).InD q → Φ ∈ 𝔔 q 0 → ∀ f : F0,
    (a0c ^ 2 • (H q * Gloc Φ.U q * H q)) (Lap (PairConcrete.aC S) Φ.U f) =
      H q (H q f) + (H q * Gloc Φ.U q * WalksG.Kp (Δ Φ.U) (H q)) f -
        (a0c ^ 2 • (H q * Gloc Φ.U q * H q))
          (constraintOp0 S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 f)) ∧
  ∃ ω : J → RWalk hD RW, (∀ j, (ω j).cubes = ((j.1.1 :: j.1.2).map fun q => (q, 0)).reverse) ∧
    let K := fun (j : J) (Φ : Quad S N) => (emb ((LinearMap.toContinuousLinearMap
      (scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2)).comp (LapC Φ.U))).comp psi
    (∃ b : J → ℝ, IsWalkFamily G (divKind β) (divKind β) 𝔔 Ct 0 (δ0 / 2) ω b K) ∧
    ∀ Φ, good Φ → ∀ s : E3, s.1 = 0 → s.2.2 = 0 →
      HasSum (fun j => K j Φ s) (emb ((LinearMap.toContinuousLinearMap (Glat Φ.U)).comp (LapC Φ.U)) s.2.1)

end TransposedWalks

/-! ### `lem:vertex-walks` -/

section VertexWalks

open WalkLocal SequenceOperators PairConcrete

variable [NeZero N]

/-- The data of the operators of the Landau gauge at a quadruple: `𝐔`, `𝐉 = D^*_𝐔K + D_𝐔ψ + p`, `𝖺 = 1`, the
Dirichlet set `D`. -/
def quadData (D : Set Fine) (Φ : Quad S N) : PairConcrete.Data S N :=
  ⟨fun _ => True, fun W => LogM (W : Mat), Φ.U, Φ.J, 1, D⟩

/-- **`λ_A = G'R_DD^*_𝐔A`** with the operators of the Dirichlet domain `D` (`R_D = RsD`, as in `DeltaAD`). -/
def lamD {G : GaugeGroup N} (hG : G.LieInput) (D : Set Fine) (Φ : Quad S N) :
    Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S) :=
  gaugeFunctionFor S hG (quadData D Φ) (SFBounds.RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D)

/-- **`Δ'_π(𝐔, 𝐉)`** with the gauge function `lamD` of the Dirichlet domain (`deltaPiFor`). -/
def deltaPiD {G : GaugeGroup N} (hG : G.LieInput) (D : Set Fine) (Φ : Quad S N) :
    Module.End ℂ (Form1 N (SequenceAverages.N0 S)) :=
  deltaPiFor S (quadData D Φ) (lamD hG D Φ)

/-- **`G_π = (Δ_𝖺 - Δ'_π(𝐔, 𝐉))^{-1}`** with the Dirichlet domain `D`, compressed as `GsD`. -/
def gpiD {G : GaugeGroup N} (hG : G.LieInput) (D : Set Fine) (Φ : Quad S N) :
    Module.End ℂ (Form1 N (SequenceAverages.N0 S)) :=
  CompressedInverse.cinv (SequenceOperators.piF1 hG D)
    (SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (PairConcrete.aC_ne S) - deltaPiD hG D Φ)

open Classical in
/-- **`lem:vertex-walks`** (core l. 10166), in the setting of `lem:divergence-walks` (`WalkSetting` with the threshold
standing for `M_w ≥ max{2N'_𝒟C_t, 64C_h²L}`): `𝔔^γ_v` (`Qv c_cube γ β`) is a family of local domains, and there are
`C_vx` and families on `𝔔^γ_v` which at every admissible quadruple on `T^{(0)}` as in `thm:walks` are expansions of:
(i) `A ↦ RD^*_𝐔A` (fields, `1`-forms, to sources) with `(C_vx, 0, (½)⁶δ₀/4)`, and `A ↦ λ_A = G'RD^*_𝐔A` (fields to fields
with their Laplacians) with `(C_vx, 1, (½)⁷δ₀/4)`;
(ii) `A ↦ 𝔰_A = (i[K, λ_A], ψ_s, ½m̃)` (fields to sources in divergence form) with `(C_vxγ, -1, (½)^{13}δ₀/4)`, the
`1`-form of `𝔰_A` being `Δ'_π(𝐔, 𝐉)A` for the forms `A` on the bonds of `Ω_D`, and the `1`-form of every term depending on `K`, `ψ`, `p` through `𝐉` only.
Reading: `ψ_s`, `m̃` of `eq:vertex` are specified there through `k₀`, `k_μ`, `m̃`, which `lem:vertex` determines only
by linearity and bounds; they enter as linear maps at each quadruple with the identity `f_{𝔰_A} = Δ'_πA`. -/
def VertexWalksStatement (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 →
  ∃ (m₀ e₀ mw : ℕ) (Mst ccube aw Cvx δ₀ : ℝ), 0 < ccube ∧ 0 < aw ∧ 0 ≤ Cvx ∧ 0 < δ₀ ∧
  ∀ γ : ℝ, 0 < γ →
  ∀ S : SeqDom, ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
    WalkSetting R₀ m₀ e₀ mw Mst S e m' →
  ∀ (RW : ℕ) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD), SFBounds.WideDom S (S.ef ⁻¹' ΩD) →
  let 𝔔 := Qv (hM := hM) (hR := hR) (N := N) G ccube γ β
  let D := S.ef ⁻¹' ΩD
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S ΩD aw Φ.U
  let F0 := Site (SequenceAverages.N0 S) → Mat
  let F1 := Form1 N (SequenceAverages.N0 S)
  let E3 := Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
  let RDs := fun Φ : Quad S N => LinearMap.toContinuousLinearMap
    (SFBounds.RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D ∘ₗ Ds1L (aC S) Φ.U)
  let lam := fun Φ : Quad S N => LinearMap.toContinuousLinearMap (lamD hG D Φ)
  IsLocalDomains G 𝔔 ∧
  -- (i)
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → F1 →L[ℂ] F0),
    IsWalkFamily G (fieldKind1 β) sourceKind 𝔔 Cvx 0 (δ₀ / 2 ^ 8) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (RDs Φ)) ∧
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad S N → F1 →L[ℂ] F0),
    IsWalkFamily G (fieldKind1 β) (fieldLapKind β) 𝔔 Cvx 1 (δ₀ / 2 ^ 9) ω b K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (lam Φ)) ∧
  -- (ii)
  ∃ (ψs : Quad S N → F1 →L[ℂ] F0) (mt : Quad S N → F1 →L[ℂ] F1) (I : Type) (ω : I → RWalk hD RW)
    (b : I → ℝ) (K : I → Quad S N → F1 →L[ℂ] E3),
    let sA := fun (Φ : Quad S N) (A : F1) =>
      ((fun μ ν x => Complex.I • (Φ.K μ ν x * lam Φ A x - lam Φ A x * Φ.K μ ν x) :
          Form2 N (SequenceAverages.N0 S)),
        (ψs Φ A : Form0 N (SequenceAverages.N0 S)), (1 / 2 : ℂ) • mt Φ A)
    IsWalkFamily G (fieldKind1 β) (divKind β) 𝔔 (Cvx * γ) (-1) (δ₀ / 2 ^ 15) ω b K ∧
    (∀ Φ, good Φ → ∀ A, HasSum (fun ι => K ι Φ A) (sA Φ A)) ∧
    (∀ Φ, good Φ → ∀ A, SequenceOperators.piF1 hG D A = A → fSource Φ.U (sA Φ A) = deltaPiD hG D Φ A) ∧
    ∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → Φ.J = Φ'.J → Admissible hD RW 𝔔 (ω ι).X Φ →
      Admissible hD RW 𝔔 (ω ι).X Φ' → ∀ A, fSource Φ.U (K ι Φ A) = fSource Φ.U (K ι Φ' A)

/-! ### `lem:landau-walks` -/

open Classical in
variable (hD RW) in
/-- **`lem:landau-walks`** (core l. 10215), for any families on `𝔔` (in the application `𝔔^γ_v`) with the constants of
`thm:walk-structure` (`G`, `W`, sources to fields, `(B'_w, 1, δ₀/4)`), `lem:divergence-walks` (`W'`, sources in
divergence form to fields, `(C_G, 1, (½)⁸δ₀/4)`) and `lem:vertex-walks`(ii) (`V`, fields to sources in divergence form,
`(C_vxγ, -1, δ_γ)`, `δ_γ = (½)^{13}δ₀/4`), with `θ_γ = c₁(δ_γ)LN''C_GC_vxγ` and `c₁(½, δ_γ/2)N''θ_γ ≤ ½`:
(i) the products `𝓡 = W'V` for the linked indices form a family with `(θ_γ, 0, (½)^{14}δ₀/4)`;
(ii) the terms of `W` together with the products `𝓡_{ι₁}⋯𝓡_{ιₙ}W_ω` (`n ≥ 1`, linked) form a family with
`(C_π, 1, (½)^{16}δ₀/4)`, `C_π = B'_w + θ_π`, the products alone with `(θ_π, 1, (½)^{16}δ₀/4)`,
`θ_π = 2c₁(δ'_γ)LN''θ_γB'_w`, `δ'_γ = (½)^{15}δ₀/4`; the same with `W'` in the place of `W` (`C_π = C_G + θ'_π`,
`θ'_π = 2c₁(δ'_γ)LN''θ_γC_G`);
(iii) at every quadruple of a set on which the inputs are expansions of `G`, `𝔰 ↦ Gf_𝔰` and `A ↦ 𝔰_A` with
`f_{𝔰_A} = Δ'_π(𝐔, 𝐉)A` for the forms `A` on the bonds of `Ω_D`, `Δ_𝖺 - Δ'_π` is invertible (on the compressed `1`-forms) and the families of (ii) are expansions
of `G_π` and `𝔰 ↦ G_πf_𝔰`, the products alone of the first of `G_π - G`. -/
def LandauWalksStatement {G : GaugeGroup N} (hG : G.LieInput) : Prop :=
  28 ≤ S.L →
  let RM : ℝ := ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let F1 := Form1 N (SequenceAverages.N0 S)
  let E3 := Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
  ∀ (β δ₀ γ : ℝ), 0 < δ₀ → 0 < γ →
    (∀ k : ℕ, k ≤ 18 → (S.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ k) ≤ RM ∧ (S.toContSeq).r1 (1 / 2) (δ₀ / 2 ^ k) ≤ RM ∧
      4 * Real.log S.L ≤ δ₀ / 2 ^ k * RM) →
  ∀ (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (Bw' CG Cvx : ℝ) {IW IW' IV : Type}
    (ωW : IW → RWalk hD RW) (bW : IW → ℝ) (KW : IW → Quad S N → F1 →L[ℂ] F1)
    (ωW' : IW' → RWalk hD RW) (bW' : IW' → ℝ) (KW' : IW' → Quad S N → E3 →L[ℂ] F1)
    (ωV : IV → RWalk hD RW) (bV : IV → ℝ) (KV : IV → Quad S N → F1 →L[ℂ] E3),
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 Bw' 1 (δ₀ / 4) ωW bW KW →
    IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 CG 1 (δ₀ / 2 ^ 10) ωW' bW' KW' →
    IsWalkFamily G (fieldKind1 β) (divKind β) 𝔔 (Cvx * γ) (-1) (δ₀ / 2 ^ 15) ωV bV KV →
  let c := fun δ : ℝ => (S.toContSeq).c1 (1 / 4) δ
  let θγ := c (δ₀ / 2 ^ 15) * S.L * countN2 S.L RW * CG * Cvx * γ
  (S.toContSeq).c1 (1 / 2) (δ₀ / 2 ^ 16) * countN2 S.L RW * θγ ≤ 1 / 2 →
  let θπ := 2 * c (δ₀ / 2 ^ 17) * S.L * countN2 S.L RW * θγ * Bw'
  let θπ' := 2 * c (δ₀ / 2 ^ 17) * S.L * countN2 S.L RW * θγ * CG
  let JR := {t : IW' × IV // (ωW' t.1).Linked (ωV t.2)}
  let KR := fun (t : JR) (Φ : Quad S N) => (KW' t.1.1 Φ).comp (KV t.1.2 Φ)
  let ωRc := fun t : JR => (ωW' t.1.1).cubes ++ (ωV t.1.2).cubes
  let Rchain := fun l : List JR => l ≠ [] ∧ l.IsChain fun t t' => (ωV t.1.2).Linked (ωW' t'.1.1)
  let JP := {w : List JR × IW // Rchain w.1 ∧ (w.1.getLast?.elim True fun t => (ωV t.1.2).Linked (ωW w.2))}
  let JP' := {w : List JR × IW' // Rchain w.1 ∧ (w.1.getLast?.elim True fun t => (ωV t.1.2).Linked (ωW' w.2))}
  let prodR := fun (l : List JR) (Φ : Quad S N) => l.foldr (fun t T => (KR t Φ).comp T) (ContinuousLinearMap.id ℂ F1)
  -- (i)
  (∃ ωR : JR → RWalk hD RW, (∀ t, (ωR t).cubes = ωRc t) ∧
    ∃ bR : JR → ℝ, IsWalkFamily G (fieldKind1 β) (fieldKind1 β) 𝔔 θγ 0 (δ₀ / 2 ^ 16) ωR bR KR) ∧
  -- (ii)
  (∃ ω₁ : IW ⊕ JP → RWalk hD RW,
    (∀ i, (ω₁ i).cubes = Sum.elim (fun w => (ωW w).cubes)
      (fun w => (w.1.1.map ωRc).flatten ++ (ωW w.1.2).cubes) i) ∧
    (∃ b₁ : IW ⊕ JP → ℝ, IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (Bw' + θπ) 1 (δ₀ / 2 ^ 18) ω₁ b₁
      (Sum.elim (fun w Φ => KW w Φ) (fun w Φ => (prodR w.1.1 Φ).comp (KW w.1.2 Φ)))) ∧
    ∃ b₂ : JP → ℝ, IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 θπ 1 (δ₀ / 2 ^ 18) (fun w => ω₁ (Sum.inr w)) b₂
      (fun w Φ => (prodR w.1.1 Φ).comp (KW w.1.2 Φ))) ∧
  (∃ ω₂ : IW' ⊕ JP' → RWalk hD RW,
    (∀ i, (ω₂ i).cubes = Sum.elim (fun w => (ωW' w).cubes)
      (fun w => (w.1.1.map ωRc).flatten ++ (ωW' w.1.2).cubes) i) ∧
    ∃ b₂ : IW' ⊕ JP' → ℝ, IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 (CG + θπ') 1 (δ₀ / 2 ^ 18) ω₂ b₂
      (Sum.elim (fun w Φ => KW' w Φ) (fun w Φ => (prodR w.1.1 Φ).comp (KW' w.1.2 Φ)))) ∧
  -- (iii)
  ∀ (D : Set Fine) (Φ : Quad S N) (sA : F1 →L[ℂ] E3), Admissible hD RW 𝔔 Set.univ Φ →
    let Gv := SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (PairConcrete.aC_ne S)
    IsWalkExpansion KW Φ (LinearMap.toContinuousLinearMap Gv) →
    IsWalkExpansion KW' Φ (LinearMap.toContinuousLinearMap (Gv ∘ₗ fSource Φ.U)) →
    IsWalkExpansion KV Φ sA →
    (∀ A, SequenceOperators.piF1 hG D A = A → fSource Φ.U (sA A) = deltaPiD hG D Φ A) →
    IsUnit (CompressedInverse.ckern (SequenceOperators.piF1 hG D)
      (SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (PairConcrete.aC_ne S) -
        deltaPiD hG D Φ)) ∧
    IsWalkExpansion (Sum.elim (fun w Φ => KW w Φ) (fun (w : JP) Φ => (prodR w.1.1 Φ).comp (KW w.1.2 Φ))) Φ
      (LinearMap.toContinuousLinearMap (gpiD hG D Φ)) ∧
    IsWalkExpansion (fun (w : JP) Φ => (prodR w.1.1 Φ).comp (KW w.1.2 Φ)) Φ
      (LinearMap.toContinuousLinearMap (gpiD hG D Φ - Gv)) ∧
    IsWalkExpansion (Sum.elim (fun w Φ => KW' w Φ) (fun (w : JP') Φ => (prodR w.1.1 Φ).comp (KW' w.1.2 Φ))) Φ
      (LinearMap.toContinuousLinearMap (gpiD hG D Φ ∘ₗ fSource Φ.U))

end VertexWalks

/-! ### `lem:block-walks` -/

section BlockWalks

open WalkLocal

variable [NeZero N]

open Classical in
variable (hD RW) in
/-- **`lem:block-walks`** (core l. 10234), for any families on `𝔔` (in the application `𝔔_u`) with the constants of
`lem:local-units`(ii) (`Qh²_□`, fields to data, `(C_lf, 1, δ₀/4)`; `Q^*h̄²_□`, data to sources, `(C_lf, 0, δ₀/4)`) and
`thm:walk-structure` (`G`, `(B'_w, 1, δ₀/4)`), all with walks of radii `0` and terms independent of the second entry,
`δ_Y = δ₀/16`:
(i) the products `𝒴 = Qh²·G·Q^*h̄²` for the linked indices form a family from data to data, radii `0`, terms independent
of the second entry, with `(C_Y, 2, δ_Y)`, `C_Y = c₁(¼, δ₀/8)c₁(¼, δ₀/4)LN''²C_lf²B'_w`, an expansion of `Y = QGQ^*` where
the factors are expansions of `Q`, `G`, `Q^*`, with `‖𝒴_ι[c, c']Z‖ ≤ b_ιa_c²e^{-δ_Yd_{ω(ι)}(c₋, c'₋)}‖Z‖`;
(ii) for `□ ∈ 𝒟_j`, `I_□ = {ι | X(ω(ι)) ⊂ □̃^{32L}}`, `1_□` the restriction to `𝐁_□ = {c | c₋ ∈ □}`,
`F_□ = 1_□(Σ_{ι ∈ I_□}𝒴_ι)1_□` is defined (the series converges), local, holomorphic and covariant at the admissible
quadruples on `□̃^{32L}`; where the factors are expansions, `E_□ = 1_□Y1_□ - F_□` has
`‖E_□[c, c']Z‖ ≤ N_𝒟C_Ya_c²e^{-11δ_YM_w}e^{-δ_Yd(c₋, c'₋)/2}‖Z‖` for `c, c' ∈ 𝐁_□`. The holomorphy is the core's, in the
`𝔤^c`-valued variables: along every complex-linear family `w ↦ v + φw` of `𝔤^c`-valued second entries and moved fields,
for a family of local domains `𝔔` (`IsLocalDomains`, openness among the `𝔤^c`-valued pairs; holomorphy in all
matrix-valued directions fails for infinite sums of terms bounded only at the admissible pairs);
(iii) `|h̄_□(c) - h̄_□(c')| ≤ C_hLd(c₋, c'₋)/M_w` for every bond `c` and `c' ∈ 𝐁_□`, with `C_h = C_{pu}L²` (`Cpu`, the
formalised constant of `lem:partition-of-unity`(ii)), which depends on `L` only.
The separation `27M/M_w ≥ 27(20 + 2R_W)L` is that of the count `N''` (`lem:walk-expansion-product`), and
`32L + 5 ≤ R_W` gives `□̃^{32L+9} ⊂ □̃^{R_W+4}` in the proof of (ii) (core l. 10251, with `R_X = 50L ≤ R_W = 200L`). -/
def BlockWalksStatement : Prop :=
  28 ≤ S.L → 27 * ((20 + 2 * RW) * S.L) ≤ S.R → 32 * S.L + 5 ≤ RW →
  let RM : ℝ := ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let E := SequenceIndex.LBond S → Mat
  let F1 := Form1 N (SequenceAverages.N0 S)
  ∀ (β δ₀ : ℝ), 0 < δ₀ →
    (S.toContSeq).r1 (1 / 4) (δ₀ / 4) ≤ RM → (S.toContSeq).r1 (1 / 4) (δ₀ / 8) ≤ RM →
    4 * Real.log S.L ≤ δ₀ / 8 * RM →
  ∀ (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (Clf Bw' : ℝ) {IQ IG IQs : Type}
    (ωQ : IQ → RWalk hD RW) (bQ : IQ → ℝ) (KQ : IQ → Quad S N → F1 →L[ℂ] E)
    (ωG : IG → RWalk hD RW) (bG : IG → ℝ) (KG : IG → Quad S N → F1 →L[ℂ] F1)
    (ωQs : IQs → RWalk hD RW) (bQs : IQs → ℝ) (KQs : IQs → Quad S N → E →L[ℂ] F1),
    IsWalkFamily G (fieldKind1 β) (dataKind S) 𝔔 Clf 1 (δ₀ / 4) ωQ bQ KQ →
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 Bw' 1 (δ₀ / 4) ωG bG KG →
    IsWalkFamily G (dataKind S) sourceKind1 𝔔 Clf 0 (δ₀ / 4) ωQs bQs KQs →
    (∀ ι, ∀ c ∈ (ωQ ι).cubes, c.2 = 0) → (∀ ι, ∀ c ∈ (ωG ι).cubes, c.2 = 0) → (∀ ι, ∀ c ∈ (ωQs ι).cubes, c.2 = 0) →
    (∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → KQ ι Φ = KQ ι Φ') → (∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → KG ι Φ = KG ι Φ') →
    (∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → KQs ι Φ = KQs ι Φ') → IsLocalDomains G 𝔔 →
  let CY := (S.toContSeq).c1 (1 / 4) (δ₀ / 8) * (S.toContSeq).c1 (1 / 4) (δ₀ / 4) * S.L * countN2 S.L RW ^ 2 *
    Clf ^ 2 * Bw'
  let J := {t : IQ × IG × IQs // (ωQ t.1).Linked (ωG t.2.1) ∧ (ωG t.2.1).Linked (ωQs t.2.2)}
  let KY := fun (t : J) (Φ : Quad S N) => (KQ t.1.1 Φ).comp ((KG t.1.2.1 Φ).comp (KQs t.1.2.2 Φ))
  ∃ ωY : J → RWalk hD RW,
    (∀ t, (ωY t).cubes = (ωQ t.1.1).cubes ++ (ωG t.1.2.1).cubes ++ (ωQs t.1.2.2).cubes) ∧
  ∃ bY : J → ℝ,
    -- (i)
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CY 2 (δ₀ / 16) ωY bY KY ∧
    (∀ t, ∀ c ∈ (ωY t).cubes, c.2 = 0) ∧ (∀ t (Φ Φ' : Quad S N), Φ.U = Φ'.U → KY t Φ = KY t Φ') ∧
    (∀ t Φ, Admissible hD RW 𝔔 (ωY t).X Φ → ∀ c c' Z,
      ‖entry (KY t Φ) c c' Z‖ ≤ bY t * vectorBlockSpacing S (cm c) ^ (2 : ℤ) *
        Real.exp (-(δ₀ / 16 * (ωY t).dist (cm c) (cm c'))) * ‖Z‖) ∧
    (∀ (Φ : Quad S N) (Qop : F1 →L[ℂ] E) (Gop : F1 →L[ℂ] F1) (Qsop : E →L[ℂ] F1), Admissible hD RW 𝔔 Set.univ Φ →
      IsWalkExpansion KQ Φ Qop → IsWalkExpansion KG Φ Gop → IsWalkExpansion KQs Φ Qsop →
      IsWalkExpansion KY Φ (Qop.comp (Gop.comp Qsop))) ∧
    -- (ii)
    (∀ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD).InD q →
      let Bq := {c : SequenceIndex.LBond S | cm c ∈ enl q 0}
      let Iq := {t : J | (ωY t).X ⊆ enl q (32 * S.L)}
      (∀ Φ, Admissible hD RW 𝔔 (enl q (32 * S.L)) Φ → Summable fun t : Iq => KY t.1 Φ) ∧
      (∀ Φ Φ', Φ.EqOn Φ' (enl q (32 * S.L)) → ∑' t : Iq, KY t.1 Φ = ∑' t : Iq, KY t.1 Φ') ∧
      (∀ (U : Config N (SequenceAverages.N0 S))
          (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
            Form1 N (SequenceAverages.N0 S))
          {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
          (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
            Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))),
        (∀ w, LieCQuad G (v + φ w)) → Admissible hD RW 𝔔 (enl q (32 * S.L)) (Quad.move U v) →
        AnalyticAt ℂ (fun w => (restrBonds Bq).comp ((∑' t : Iq, KY t.1 (Quad.move U (v + φ w))).comp
          (restrBonds Bq))) 0) ∧
      (∀ Φ (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, u x ∈ G.complexified) →
        Admissible hD RW 𝔔 (enl q (32 * S.L)) Φ →
        Admissible hD RW 𝔔 (enl q (32 * S.L)) (Φ.gauge u) → ∀ f,
          (restrBonds Bq) ((∑' t : Iq, KY t.1 (Φ.gauge u)) ((restrBonds Bq) ((dataKind S).act u f))) =
            (dataKind S).act u ((restrBonds Bq) ((∑' t : Iq, KY t.1 Φ) ((restrBonds Bq) f)))) ∧
      ∀ (Φ : Quad S N) (Qop : F1 →L[ℂ] E) (Gop : F1 →L[ℂ] F1) (Qsop : E →L[ℂ] F1), Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansion KQ Φ Qop → IsWalkExpansion KG Φ Gop → IsWalkExpansion KQs Φ Qsop →
        let Eq := (restrBonds Bq).comp ((Qop.comp (Gop.comp Qsop)).comp (restrBonds Bq)) -
          (restrBonds Bq).comp ((∑' t : Iq, KY t.1 Φ).comp (restrBonds Bq))
        ∀ c ∈ Bq, ∀ c' ∈ Bq, ∀ Z, ‖entry Eq c c' Z‖ ≤ countND RW * CY * vectorBlockSpacing S (cm c) ^ (2 : ℤ) *
          Real.exp (-(11 * (δ₀ / 16) * (S.L : ℝ) ^ S.mM)) * Real.exp (-(δ₀ / 32 * S.dF (cm c) (cm c'))) * ‖Z‖) ∧
    -- (iii)
    ∀ q : Cube S hM hR, ∀ c c' : SequenceIndex.LBond S, cm c' ∈ enl q 0 →
      |hWDir S hM hR hD q (cm c) - hWDir S hM hR hD q (cm c')| ≤
        PartitionUnity.Cpu S.L * (S.L : ℝ) ^ 2 * S.L * S.dF (cm c) (cm c') / (S.L : ℝ) ^ S.mM

end BlockWalks

/-! ### `lem:block-extension` -/

section BlockExtension

open WalkLocal SFBounds RetainedUnit

variable [NeZero N]

open Classical in
/-- **`lem:block-extension`** (core l. 10260), in the setting of `lem:block-walks` (the setting of `thm:walks` as
formalised, `WalkSetting`; radii `32L ≤ R_X ≤ R_W`; the old sequence with the block size `M_w = L^{m_M}` has the
separation `27M/M_w ≥ 27(20 + 2R_W)L`, `M ≥ (20 + 2R_W)LM_w` of `def:parameter-operators`(i); a wide Dirichlet domain,
l. 1865), for every number `c_cube > 0` (that of `lem:cube-setting` and `lem:local-units`) and every `a_w > 0` (that of
`thm:walks`). Norms of `𝐁` are written through the exponent `a₀𝐁`, in the convention of `SmallWith`
(`L^j‖a₀𝐁‖ = a_j‖𝐁‖`). There are `c_E ∈ (0, min{⅛, c_cube}]`, `C_E`, `C_χ`, and the parameters and constants
`P, a, θ, C_Q, κ, γ_b, C_T, C_P, C_R` of `prop:pair-operators` (`prop:divergence-operators` with its chart), fixed by
`L`, `G`, `β`, `c_cube`, `a_w`, such that `𝔔_Y` is a family of local domains with `𝔔_Y(□, 0) ⊂ 𝔔_u(□)`, and for every
`□ ∈ 𝒟_j` and every quadruple on `□̃^{R_X+9}` admissible for `𝔔_Y`, with the configuration `𝐔`, there are `v` with values
in `G` and `𝐁` with values in `𝔤^c` such that `𝐔^♭ = e^{ia₀𝐁}` satisfies: (a) `𝐔^♭ = 𝐔^v` on the bonds of `□̃^{32L}`;
(b) `𝐔^♭` is regular with `(0, α₁^♭)`, `α₁^♭ = C_Ec_E`, with the trivial gauge field, and `(𝐔^♭, 0)` is admissible for
`𝔔_u` on `T^{(0)}`; (c) `𝐔^♭` is as in `thm:walks`, and `prop:pair-operators` applies to the old sequence regarded
with the block size `M_1 = L^{m_sf}` (`retainedBaseReblock`) at `(𝐔^♭, 0)`, with the gauge field `id`, `ε_p = 0`,
`α₁ = α₁^♭`, `γ = 0`: its chart `RetainedDivergenceOperatorChartAt` holds there (it contains `C_Tα₁^♭ ≤ γ_b/8`, the
block form of `prop:pair-operators`(ii), and `thm:propagators`); (d) for `K ≥ 32L` with `□̃^{K+9} ⊂ □̃^{R_W+9}`,
`0 < c ≤ c_E`, and `𝐔` small on `□̃^{K+9}` with `α + α₁ < c` (unit `a_j`), there are `v` (values in `G`) and `𝐁`
vanishing outside `□̃^{K+1}` with `e^{ia₀𝐁} = 𝐔^v` on the bonds of `□̃^K` and `a_j‖𝐁‖ + a_j²‖∇_{id}𝐁‖ ≤ 16(3 + C_χ)c`,
the norms being the suprema over all bonds. -/
def BlockExtensionStatement (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 → ∀ ccube : ℝ, 0 < ccube → ∀ aw : ℝ, 0 < aw →
  ∃ (m₀ e₀ mw : ℕ) (Mst cE CE Cχ : ℝ) (P : RetainedPropagatorCorollaryParameters R₀.L) (a θ CQ κ γb CT CP CR : ℝ),
    0 < cE ∧ cE ≤ 1 / 8 ∧ cE ≤ ccube ∧ 0 ≤ CE ∧ 0 ≤ Cχ ∧ 0 < γb ∧
  ∀ S : SeqDom, ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
    WalkSetting R₀ m₀ e₀ mw Mst S e m' →
  ∀ (RX RW : ℕ), 32 * S.L ≤ RX → RX ≤ RW → 27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD), S.IsWide ΩD →
  let 𝔔Y := QY (hM := hM) (hR := hR) (N := N) G ccube cE RX
  let 𝔔u := Qu (hM := hM) (hR := hR) (N := N) G ccube
  let a0c : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  let flat := fun B : Form1 N (SequenceAverages.N0 S) => AverageHolo.moveC (1 : Config N (SequenceAverages.N0 S)) B
  let onBonds := fun (X : Set (Site (SequenceAverages.N0 S))) (P : Fin 4 → Site (SequenceAverages.N0 S) → Prop) =>
    ∀ μ x, x ∈ X → x + unit _ μ ∈ X → P μ x
  let α₁f := CE * cE
  (IsLocalDomains G 𝔔Y ∧ ∀ q, 𝔔Y q 0 ⊆ 𝔔u q 0) ∧
  (∀ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD).InD q → ∀ Φ : Quad S N,
    Admissible hD RW 𝔔Y (enl q (RX + 9)) Φ →
    ∃ (v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (B : Form1 N (SequenceAverages.N0 S)),
      (∀ x, v x ∈ G.carrier) ∧ (∀ μ x, B μ x ∈ G.lieC) ∧
      -- (a)
      onBonds (enl q (32 * S.L)) (fun μ x => flat B μ x = Φ.U.gauge v μ x) ∧
      -- (b)
      RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) (1 : Config N (SequenceAverages.N0 S)) B α₁f ∧
      Admissible hD RW 𝔔u Set.univ (Quad.ofPair (flat B) 0) ∧
      -- (c)
      WalkConfig G S ΩD aw (flat B) ∧
      ∃ hm : P.size.m_sf ≤ S.mM,
        RetainedDivergenceOperatorChartAt (S := retainedBaseReblock S P.size.m_sf hm (retained_base_cells hm)) hG P
          ΩD (1 : Config N (SequenceAverages.N0 S)) B 0 α₁f a θ CQ κ γb CT CP CR) ∧
  -- (d)
  ∀ (q : Cube S hM hR) (K : ℕ) (c : ℝ), 32 * S.L ≤ K → enl q (K + 9) ⊆ enl q (RW + 9) → 0 < c → c ≤ cE →
  ∀ (U0 : Config N (SequenceAverages.N0 S)) (A'' : Form1 N (SequenceAverages.N0 S)) (α α₁ : ℝ),
    0 ≤ α → 0 ≤ α₁ → α + α₁ < c → SmallWith G S q.1 (enl q (K + 9)) U0 A'' α α₁ →
  ∃ (v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (B : Form1 N (SequenceAverages.N0 S)),
    (∀ x, v x ∈ G.carrier) ∧ (∀ μ x, x ∉ enl q (K + 1) → B μ x = 0) ∧
    onBonds (enl q K) (fun μ x => flat B μ x = (AverageHolo.moveC U0 A'').gauge v μ x) ∧
    ∀ μ ν x, (S.L : ℝ) ^ (q.1 : ℕ) * ‖B μ x‖ + ((S.L : ℝ) ^ (q.1 : ℕ)) ^ 2 * ‖B μ (x + unit _ ν) - B μ x‖ ≤
      16 * (3 + Cχ) * c

end BlockExtension

/-! ### `lem:block-inverse-walks` -/

section BlockInverseWalks

open WalkLocal SFBounds SequenceOperators

variable [NeZero N]

/-- `𝐁₁` with a Dirichlet domain: the positive bonds of the layers with both ends in `Ω_D`. -/
def bondsIn (ΩD : Set (Tor (ellT S.L S.mT))) : Set (SequenceIndex.LBond S) :=
  {c | c.1.2.1 ∈ ΩD ∧ S.bend c.1.1 c.1.2.1 c.1.2.2 ∈ ΩD}

open Classical in
/-- **`lem:block-inverse-walks`** (core l. 10322), in the setting of `lem:block-extension`, with the numbers
`eq:block-inverse-constants` (`θ_Γ`, `C_Γ`, `C_inv`, `C_Θ`, `θ_Θ`, from `γ_b`, `κ'_b`, `δ₀`, `C_h`, `C_Y`) under
`eq:block-inverse-conditions`, for the family `(𝒴_ι)` of `lem:block-walks`(i) (here: any family on `𝔔_Y` with its
properties, radii `0`, independent of the second entry, with its entry bound, which at the quadruples as in `thm:walks`
is an expansion of the actual `Y = QGQ^*`): (i) for `□ ∈ 𝒟` and every quadruple on `□̃^{R_X+9}` admissible for `𝔔_Y`,
`F_□` is invertible on the functions on `𝐁_□`, `Γ_□ = F_□^{-1}1_□`, `‖Γ_□[c, c']Z‖ ≤ 2√Nγ_b^{-1}a_c^{-3}a_{c'}e^{-θ_Γd}‖Z‖`;
(ii) `h̄_□Γ_□h̄_□` and `Γ_□h̄_□` with the walks `((□, R_X))` are families on `𝔔_Y` with `(C_Γ, -2, θ_Γ)`; (iii) the
part of the hypotheses of `lem:parametrix-walks` not already given: the entries of `1_□𝒴_ι1_□`, `ι ∉ I_□`, are at most
`τb_ιa_c²e^{-δ_Yd_ω/2}`, `τ = e^{-11δ_YM_w}`; (iv) if `c₁(½, θ_Γ/4)N''θ_Θ ≤ ½`, there is a family on `𝔔_Y` (formed as in
`lem:parametrix-walks`(ii)) with `(C_inv, -2, θ_Γ/8)`, and at every admissible quadruple on `T^{(0)}` as in `thm:walks`
`Y` is invertible on the `𝔤^c`-valued data on `𝐁₁` and the family is an expansion of `Y^{-1}`. -/
def BlockInverseWalksStatement (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 →
  ∃ (m₀ e₀ mw : ℕ) (Mst ccube cE aw γb κb δ₀ Ch : ℝ), 0 < ccube ∧ 0 < cE ∧ 0 < aw ∧ 0 < γb ∧ 0 < κb ∧ 0 < δ₀ ∧
    1 ≤ Ch ∧
  ∀ S : SeqDom, ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
    WalkSetting R₀ m₀ e₀ mw Mst S e m' →
  ∀ (RX RW : ℕ), 32 * S.L ≤ RX → RX ≤ RW →
  ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD), SFBounds.WideDom S (S.ef ⁻¹' ΩD) →
  let 𝔔 := QY (hM := hM) (hR := hR) (N := N) G ccube cE RX
  let E := SequenceIndex.LBond S → Mat
  let D := S.ef ⁻¹' ΩD
  let δY := δ₀ / 16
  let Mw : ℝ := (S.L : ℝ) ^ S.mM
  let inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop := fun _ => True
  let lg : (Matrix (Fin N) (Fin N) ℂ)ˣ → Mat := fun W => LogM (W : Mat)
  let Yact := fun U : Config N (SequenceAverages.N0 S) => LinearMap.toContinuousLinearMap
    (Qseq S inN lg U ∘ₗ GsD S hG inN lg U 1 D (PairConcrete.aC_ne S) ∘ₗ QseqStar S inN lg U)
  let Pd : E →L[ℂ] E := (LinearMap.toContinuousLinearMap (piFun hG (SequenceIndex.LBond S))).comp
    (restrBonds (bondsIn ΩD))
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S ΩD aw Φ.U
  let c1 := fun (α δ : ℝ) => (S.toContSeq).c1 α δ
  let θΓ := min (δ₀ / 64) (γb * δ₀ / (192 * κb * c1 (1 / 2) (δ₀ / 16)))
  let CΓ := 8 * S.L * Real.sqrt N / γb
  let Cinv := CΓ * (1 + c1 (1 / 4) (θΓ / 4))
  ∀ (CY : ℝ) {I : Type} (ωY : I → RWalk hD RW) (bY : I → ℝ) (KY : I → Quad S N → E →L[ℂ] E),
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CY 2 δY ωY bY KY →
    (∀ ι, ∀ c ∈ (ωY ι).cubes, c.2 = 0) → (∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → KY ι Φ = KY ι Φ') →
    (∀ ι Φ, Admissible hD RW 𝔔 (ωY ι).X Φ → ∀ c c' Z, ‖entry (KY ι Φ) c c' Z‖ ≤
      bY ι * vectorBlockSpacing S (cm c) ^ (2 : ℤ) * Real.exp (-(δY * (ωY ι).dist (cm c) (cm c'))) * ‖Z‖) →
    (∀ Φ, good Φ → IsWalkExpansion KY Φ (Yact Φ.U)) →
    64 * Real.sqrt N * (S.L : ℝ) ^ 3 * countND RW * CY * c1 (1 / 2) (δY / 2) * Real.exp (-(11 * δY * Mw)) ≤ γb →
  let CΘ := 4 * c1 (1 / 4) θΓ * (S.L : ℝ) ^ 3 * countN2 S.L RW * Ch * CY * CΓ
  let θΘ := CΘ * ((δY * Mw)⁻¹ + Real.exp (-(11 * δY * Mw)))
  let Bq := fun q : Cube S hM hR => {c : SequenceIndex.LBond S | cm c ∈ enl q 0}
  let Iq := fun q : Cube S hM hR => {ι : I | (ωY ι).X ⊆ enl q (32 * S.L)}
  let F := fun (q : Cube S hM hR) (Φ : Quad S N) =>
    (restrBonds (Bq q)).comp ((∑' ι : Iq q, KY ι.1 Φ).comp (restrBonds (Bq q)))
  let hbar := fun q : Cube S hM hR => LinearMap.toContinuousLinearMap
    (LinearMap.pi fun c => (((hWDir S hM hR hD q (cm c) : ℝ) : ℂ)) • (LinearMap.proj c : E →ₗ[ℂ] Mat))
  -- (i)
  (∃ Γ : Cube S hM hR → Quad S N → E →L[ℂ] E,
    (∀ q Φ, (toDomainsDirichlet S hM hR hD).InD q → Admissible hD RW 𝔔 (enl q (RX + 9)) Φ →
      (F q Φ).comp (Γ q Φ) = restrBonds (Bq q) ∧ (Γ q Φ).comp (F q Φ) = restrBonds (Bq q) ∧
      Γ q Φ = (Γ q Φ).comp (restrBonds (Bq q)) ∧
      ∀ c c' Z, ‖entry (Γ q Φ) c c' Z‖ ≤ 2 * Real.sqrt N / γb * vectorBlockSpacing S (cm c) ^ (-3 : ℤ) *
        vectorBlockSpacing S (cm c') * Real.exp (-(θΓ * S.dF (cm c) (cm c'))) * ‖Z‖) ∧
    -- (ii)
    let Dq := {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}
    ∀ ω₁ : Dq → RWalk hD RW, (∀ q, (ω₁ q).cubes = [(q.1, RX)]) →
      (∃ b₁ : Dq → ℝ, IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CΓ (-2) θΓ ω₁ b₁
        (fun q Φ => (hbar q.1).comp ((Γ q.1 Φ).comp (hbar q.1)))) ∧
      ∃ b₂ : Dq → ℝ, IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CΓ (-2) θΓ ω₁ b₂
        (fun q Φ => (Γ q.1 Φ).comp (hbar q.1))) ∧
  -- (iii)
  (∀ q ι, ι ∉ Iq q → ∀ Φ, Admissible hD RW 𝔔 (ωY ι).X Φ → ∀ c c' Z,
    ‖entry ((restrBonds (Bq q)).comp ((KY ι Φ).comp (restrBonds (Bq q)))) c c' Z‖ ≤
      Real.exp (-(11 * δY * Mw)) * bY ι * vectorBlockSpacing S (cm c) ^ (2 : ℤ) *
        Real.exp (-(δY / 2 * (ωY ι).dist (cm c) (cm c'))) * ‖Z‖) ∧
  -- (iv)
  ((S.toContSeq).c1 (1 / 2) (θΓ / 4) * countN2 S.L RW * θΘ ≤ 1 / 2 →
    ∃ (J : Type) (ω : J → RWalk hD RW) (b : J → ℝ) (K : J → Quad S N → E →L[ℂ] E),
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 Cinv (-2) (θΓ / 8) ω b K ∧
      ∀ Φ, good Φ → ∃ Inv : E →L[ℂ] E,
        Inv.comp ((Yact Φ.U).comp Pd) = Pd ∧ Pd.comp ((Yact Φ.U).comp Inv) = Pd ∧ Inv = Pd.comp (Inv.comp Pd) ∧
        IsWalkExpansion K Φ Inv)

end BlockInverseWalks

/-! ### `lem:perturbed-block-inverse`, `cor:landau-block-inverse` -/

section PerturbedBlock

open WalkLocal SFBounds SequenceOperators

variable [NeZero N]

open Classical in
variable (hD RW) in
/-- **`lem:perturbed-block-inverse`** (core l. 10349), for a family `(𝒴^{-1}_κ)` with the properties of
`lem:block-inverse-walks`(iv) (on `𝔔_Y`, `(C_inv, -2, θ_Γ/8)`, terms independent of the second entry, an expansion of an
inverse `Y^{-1}` of `Y` on the range of a projection `P` at the quadruples of a set), and a family `(𝒵_ι)` on `𝔔` with
`(θ_Z, 2, δ')`, where `(𝐔, 0) ∈ 𝔔_Y(□, r)` whenever `(𝐔, K, ψ, p) ∈ 𝔔(□, r)`, `δ_D = min{θ_Γ/8, δ'}`,
`θ_{ZY} = c₁(¼, δ_D)L²N''C_invθ_Z`, `c₁(½, δ_D/4)N''θ_{ZY} ≤ ½`: with `𝒲 = (-𝒵)·𝒴^{-1}` for the linked indices, the terms
`𝒴^{-1}_κ` together with `𝒴^{-1}_κ𝒲_{κ₁}⋯𝒲_{κₙ}` (`n ≥ 1`, linked) form a family on `𝔔` with
`(C_inv(1 + c₁(¼, δ_D/4)), -2, δ_D/8)`; where `(𝒵_ι)` is an expansion of `𝒵` (with `𝒵 = P𝒵P`), `Y + 𝒵` is invertible on the
range of `P` and the family is an expansion of `(Y + 𝒵)^{-1}`. -/
def PerturbedBlockInverseStatement : Prop :=
  28 ≤ S.L →
  let RM : ℝ := ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let E := SequenceIndex.LBond S → Mat
  ∀ (𝔔 𝔔Y : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)),
    (∀ q r Φ, Φ ∈ 𝔔 q r → Quad.ofPair Φ.U 0 ∈ 𝔔Y q r) →
  ∀ (Cinv θΓ θZ δ' : ℝ), 0 < θΓ → 0 < δ' →
  let δD := min (θΓ / 8) δ'
  (∀ k : ℕ, k ≤ 3 → (S.toContSeq).r1 (1 / 4) (δD / 2 ^ k) ≤ RM ∧ (S.toContSeq).r1 (1 / 2) (δD / 2 ^ k) ≤ RM ∧
    8 * Real.log S.L ≤ δD / 2 ^ k * RM) →
  let θZY := (S.toContSeq).c1 (1 / 4) δD * (S.L : ℝ) ^ 2 * countN2 S.L RW * Cinv * θZ
  (S.toContSeq).c1 (1 / 2) (δD / 4) * countN2 S.L RW * θZY ≤ 1 / 2 →
  ∀ {IY IZ : Type} (ωY : IY → RWalk hD RW) (bY : IY → ℝ) (KY : IY → Quad S N → E →L[ℂ] E)
    (ωZ : IZ → RWalk hD RW) (bZ : IZ → ℝ) (KZ : IZ → Quad S N → E →L[ℂ] E),
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔Y Cinv (-2) (θΓ / 8) ωY bY KY →
    (∀ κ (Φ Φ' : Quad S N), Φ.U = Φ'.U → KY κ Φ = KY κ Φ') →
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 θZ 2 δ' ωZ bZ KZ →
  let JW := {t : IZ × IY // (ωZ t.1).Linked (ωY t.2)}
  let KW := fun (t : JW) (Φ : Quad S N) => -((KZ t.1.1 Φ).comp (KY t.1.2 Φ))
  let JP := {w : IY × List JW // (w.2.head?.elim True fun t => (ωY w.1).Linked (ωZ t.1.1)) ∧
    w.2.IsChain fun t t' => (ωY t.1.2).Linked (ωZ t'.1.1)}
  let Kfam : IY ⊕ JP → Quad S N → E →L[ℂ] E := Sum.elim (fun κ Φ => KY κ Φ)
    (fun w Φ => (KY w.1.1 Φ).comp (w.1.2.foldr (fun t T => (KW t Φ).comp T) (ContinuousLinearMap.id ℂ E)))
  ∃ ω' : IY ⊕ JP → RWalk hD RW,
    (∀ i, (ω' i).cubes = Sum.elim (fun κ => (ωY κ).cubes)
      (fun w => (ωY w.1.1).cubes ++ (w.1.2.map fun t => (ωZ t.1.1).cubes ++ (ωY t.1.2).cubes).flatten) i) ∧
    (∃ b' : IY ⊕ JP → ℝ, IsWalkFamily G (dataKind S) (dataKind S) 𝔔
      (Cinv * (1 + (S.toContSeq).c1 (1 / 4) (δD / 4))) (-2) (δD / 8) ω' b' Kfam) ∧
    ∀ (Φ : Quad S N) (P Yop Yinv Zop : E →L[ℂ] E), Admissible hD RW 𝔔 Set.univ Φ →
      Yinv.comp (Yop.comp P) = P → P.comp (Yop.comp Yinv) = P → Yinv = P.comp (Yinv.comp P) →
      IsWalkExpansion KY Φ Yinv → Zop = P.comp (Zop.comp P) → IsWalkExpansion KZ Φ Zop →
      ∃ Inv : E →L[ℂ] E, Inv.comp ((Yop + Zop).comp P) = P ∧ P.comp ((Yop + Zop).comp Inv) = P ∧
        Inv = P.comp (Inv.comp P) ∧ IsWalkExpansion Kfam Φ Inv

open Classical in
/-- **`cor:landau-block-inverse`** (core l. 10357). `𝔔_X` (`QX`) is a family of local domains with `𝔔_X(□, 0) ⊂ 𝔔^γ_v(□)`
and `(𝐔, 0) ∈ 𝔔_Y(□, r)` for `(𝐔, K, ψ, p) ∈ 𝔔_X(□, r)` (so the families on `𝔔^γ_v` and of `lem:local-units`(ii) are
families on `𝔔_X`); (i) for any families with the constants of `lem:local-units`(ii) (`Qh²`, `Q^*h̄²`, `(C_lf, ·, δ₀/4)`)
and of the products of `lem:landau-walks`(ii) (`G_π - G`, `(θ_π, 1, δ_π)`, `δ_π = (½)^{16}δ₀/4`), the products
`Qh²·(G_π - G)·Q^*h̄²` for the linked indices form a family with `(θ_Z, 2, δ_π/4)`,
`θ_Z = c₁(¼, δ_π/2)c₁(¼, δ_π)LN''²C_lf²θ_π`, an expansion of `Q(G_π - G)Q^*` where the factors expand `Q`, `G_π - G`, `Q^*`;
(ii) under the conditions of `lem:perturbed-block-inverse` (`δ' = δ_π/4`), `QG_πQ^*` is invertible on the `𝔤^c`-valued
data on `𝐁₁` at the quadruples where the families expand the actual operators — the statement of (ii) is
`PerturbedBlockInverseStatement` with `Y = QGQ^*`, `𝒵 = Q(G_π - G)Q^*`, whose sum is `QG_πQ^*`. -/
def LandauBlockInverseStatement (G : GaugeGroup N) : Prop :=
  28 ≤ S.L →
  let RM : ℝ := ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let E := SequenceIndex.LBond S → Mat
  let F1 := Form1 N (SequenceAverages.N0 S)
  ∀ (ccube cE γ β : ℝ) (RX : ℕ),
    let 𝔔X := QX (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β
    (IsLocalDomains G 𝔔X ∧ (∀ q, 𝔔X q 0 ⊆ Qv (hM := hM) (hR := hR) (N := N) G ccube γ β q 0) ∧
      ∀ q r Φ, Φ ∈ 𝔔X q r → Quad.ofPair Φ.U 0 ∈ QY (hM := hM) (hR := hR) (N := N) G ccube cE RX q r) ∧
  ∀ (β' δ₀ Clf θπ : ℝ), 0 < δ₀ →
  let δπ := δ₀ / 2 ^ 18
  (S.toContSeq).r1 (1 / 4) δπ ≤ RM → (S.toContSeq).r1 (1 / 4) (δπ / 2) ≤ RM → 4 * Real.log S.L ≤ δπ / 2 * RM →
  ∀ {IQ IP IQs : Type}
    (ωQ : IQ → RWalk hD RW) (bQ : IQ → ℝ) (KQ : IQ → Quad S N → F1 →L[ℂ] E)
    (ωP : IP → RWalk hD RW) (bP : IP → ℝ) (KP : IP → Quad S N → F1 →L[ℂ] F1)
    (ωQs : IQs → RWalk hD RW) (bQs : IQs → ℝ) (KQs : IQs → Quad S N → E →L[ℂ] F1),
    IsWalkFamily G (fieldKind1 β') (dataKind S) 𝔔X Clf 1 (δ₀ / 4) ωQ bQ KQ →
    IsWalkFamily G sourceKind1 (fieldKind1 β') 𝔔X θπ 1 δπ ωP bP KP →
    IsWalkFamily G (dataKind S) sourceKind1 𝔔X Clf 0 (δ₀ / 4) ωQs bQs KQs →
  let θZ := (S.toContSeq).c1 (1 / 4) (δπ / 2) * (S.toContSeq).c1 (1 / 4) δπ * S.L * countN2 S.L RW ^ 2 *
    Clf ^ 2 * θπ
  let J := {t : IQ × IP × IQs // (ωQ t.1).Linked (ωP t.2.1) ∧ (ωP t.2.1).Linked (ωQs t.2.2)}
  let KZ := fun (t : J) (Φ : Quad S N) => (KQ t.1.1 Φ).comp ((KP t.1.2.1 Φ).comp (KQs t.1.2.2 Φ))
  ∃ ωZ : J → RWalk hD RW,
    (∀ t, (ωZ t).cubes = (ωQ t.1.1).cubes ++ (ωP t.1.2.1).cubes ++ (ωQs t.1.2.2).cubes) ∧
    (∃ bZ : J → ℝ, IsWalkFamily G (dataKind S) (dataKind S) 𝔔X θZ 2 (δπ / 4) ωZ bZ KZ) ∧
    ∀ (Φ : Quad S N) (Qop : F1 →L[ℂ] E) (Pop : F1 →L[ℂ] F1) (Qsop : E →L[ℂ] F1), Admissible hD RW 𝔔X Set.univ Φ →
      IsWalkExpansion KQ Φ Qop → IsWalkExpansion KP Φ Pop → IsWalkExpansion KQs Φ Qsop →
      IsWalkExpansion KZ Φ (Qop.comp (Pop.comp Qsop))

end PerturbedBlock

/-! ### `lem:minimiser-walks` -/

section MinimiserWalks

open WalkLocal SFBounds SequenceOperators PairConcrete ConcretePairing CompressedInverse

variable [NeZero N]

/-- **`H = G_πQ^*(QG_πQ^*)^{-1}`** with the Dirichlet domain (`gpiD`), the inverse on the data with values in `𝔤^c` on
the layer bonds with both ends in `D` (`piRet`). -/
def hpiD {G : GaugeGroup N} (hG : G.LieInput) (D : Set Fine) (Φ : Quad S N) :
    (SequenceIndex.LBond S → Mat) →ₗ[ℂ] Form1 N (SequenceAverages.N0 S) :=
  Hop (BlockFormDirichlet.piRet hG S (S.ef '' D)) (gpiD hG D Φ) (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U)
    (QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U)

/-- The functional `ν ↦ 2Σ_c a_c⁴ tr ν(c)w(c)` on the data on the layers, `tr` the normalised trace `ntr` of the
pairings of the formalisation (`wpair`, `pairForm1`). -/
def dataFunctional (w : SequenceIndex.LBond S → Mat) : (SequenceIndex.LBond S → Mat) →ₗ[ℂ] ℂ :=
  ∑ c, (((2 * c.ac ^ 4 : ℝ) : ℂ)) • (((N : ℂ)⁻¹ • Matrix.traceLinearMap (Fin N) ℂ ℂ) ∘ₗ
    LinearMap.mulRight ℂ (w c) ∘ₗ LinearMap.proj c)

/-- **`Δ^{(2)}_w`**: the symmetric operator with `⟨A₁, Δ^{(2)}_wA₂⟩ = 2Σ_ca_c⁴ tr 𝖢^{(2)}(A₁, A₂)(c)w(c)`
(`lem:minimiser-walks`(iv); `w = 𝒯_κ𝔰_𝐉` for a term, `w = H^T𝐉` for `Δ^{(2)}`). -/
def delta2w (U : Config N (SequenceAverages.N0 S)) (w : SequenceIndex.LBond S → Mat) :
    Module.End ℂ (Form1 N (SequenceAverages.N0 S)) :=
  symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S))
    ((C2 S (fun _ => True) (fun W => LogM (W : Mat)) U).compr₂ (dataFunctional w))

/-- The doubled walk `ω̂`: the cubes `□₀, …, □_m, □_{m-1}, …, □₀` with their radii (before `lem:minimiser-walks`). -/
def doubledCubes (l : List (Cube S hM hR × ℕ)) : List (Cube S hM hR × ℕ) := l ++ l.dropLast.reverse

/-- `M` is **large for the rate `δ`** (before `lem:minimiser-walks`): `27M ≥ r₁(¼, 2^{-k}δ)`, `27M ≥ r₁(½, 2^{-k}δ)`,
`27·2^{-k}δM ≥ 16 log L` for `0 ≤ k ≤ 20` (`27M` the separation product). -/
def LargeFor (δ : ℝ) : Prop :=
  ∀ k : ℕ, k ≤ 20 → (S.toContSeq).r1 (1 / 4) (δ / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
    (S.toContSeq).r1 (1 / 2) (δ / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
    16 * Real.log S.L ≤ δ / 2 ^ k * ((S.R * S.L ^ S.mM : ℕ) : ℝ)

open Classical in
variable (hD RW) in
/-- **`lem:minimiser-walks`** (core l. 10378), for any families on `𝔔` (in the application `𝔔_X`; `𝔔_Y` for (ii)) with
the constants of the lemmata they come from — `G_π` and the second family of `lem:landau-walks`(ii) (`(C_π, 1, δ_π)`),
`Qh²`, `Q^*h̄²` (`(C_lf, ·, δ₀/4)`), `(QG_πQ^*)^{-1}` (`(C^{inv}_X, -2, δ_D/8)`), `G` and `Y^{-1}` on `𝔔_Y` (`(B'_w, 1, δ₀/4)`,
`(C_inv, -2, θ_Γ/8)`, independent of the second entry) — `δ_D = min{θ_Γ/8, δ_π/4}`, `C^{inv}_X = C_inv(1 + c₁(¼, δ_D/4))`, `M`
large for `δ_D` and `θ_Γ`, and the constants `C_H`, `C_{H₀}`, `C'_T`, `C'_Δ` verbatim (`C_Q` of `eq:average-kernels`):
(i) `G_π·Q^*h̄²·(QG_πQ^*)^{-1}` (linked) is a family, data to fields, `(C_H, -1, 2^{-5}δ_D)`, an expansion of `H` where the
factors expand `G_π`, `Q^*`, `(QG_πQ^*)^{-1}`;
(ii) `G·Q^*h̄²·Y^{-1}` on `𝔔_Y`, `(C_{H₀}, -1, 2^{-5}θ_Γ)`, independent of the second entry, an expansion of `H₀`;
(iii) `(QG_πQ^*)^{-1}·Qh²·W'` (`W'` the second family of `lem:landau-walks`(ii)), sources in divergence form to data,
`(C'_T, 0, 2^{-4}δ_D)`, each output vanishing at the bonds `c` with `c₋` outside the first cube `□₀` of its walk, an
expansion of `𝔰 ↦ (QG_πQ^*)^{-1}QG_πf_𝔰`; this is `H^Tf_𝔰` (`⟨ν, (QG_πQ^*)^{-1}QG_πA⟩ = ⟨Hν, A⟩` for the actual operators);
(iv) `Δ^{(2)}_κ = delta2w(𝒯_κ𝔰_𝐉)`, `𝔰_𝐉 = (K, ψ, p)`, with the doubled walks `ω̂(κ)`, form a family from fields to sources
with `(C'_ΔC'_Tγ, -1, 2^{-6}δ_D)` on quadruples of `𝔔^γ_v`-size `γ`, an expansion of `delta2w(Σ_κ𝒯_κ𝔰_𝐉)`, which is
`Δ^{(2)}` by (iii) and the definition of `Δ^{(2)}`. -/
def MinimiserWalksStatement {G : GaugeGroup N} (hG : G.LieInput) : Prop :=
  28 ≤ S.L →
  ∃ CQ : ℝ, 0 ≤ CQ ∧
  let E := SequenceIndex.LBond S → Mat
  let F1 := Form1 N (SequenceAverages.N0 S)
  let E3 := Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
  ∀ (β δ₀ θΓ Cπ Clf Cinv Bw' γ : ℝ), 0 < δ₀ → 0 < θΓ → 0 < γ →
  let δπ := δ₀ / 2 ^ 18
  let δD := min (θΓ / 8) (δπ / 4)
  let c1 := fun (α δ : ℝ) => (S.toContSeq).c1 α δ
  let N2 := countN2 S.L RW
  let CXinv := Cinv * (1 + c1 (1 / 4) (δD / 4))
  let CH := c1 (1 / 4) (δD / 2 ^ 4) * c1 (1 / 4) (δD / 2 ^ 3) * (S.L : ℝ) ^ 4 * N2 ^ 2 * Cπ * Clf * CXinv
  let CH0 := c1 (1 / 4) (θΓ / 2 ^ 4) * c1 (1 / 4) (θΓ / 2 ^ 3) * (S.L : ℝ) ^ 4 * N2 ^ 2 * Bw' * Clf * Cinv
  let CT' := c1 (1 / 4) (δD / 2 ^ 3) * c1 (1 / 4) δπ * (S.L : ℝ) ^ 3 * N2 ^ 2 * CXinv * Clf * Cπ
  let CΔ' := 160 * N * CQ * (S.L : ℝ) ^ 9 * c1 (1 / 2) (δD / 2 ^ 5) * Real.exp (18 * (S.L : ℝ) ^ 2)
  LargeFor (S := S) δD → LargeFor (S := S) θΓ → LargeFor (S := S) δ₀ →
  ∀ (𝔔 𝔔Y : DomFamily (S := S) (hM := hM) (hR := hR) (N := N))
    {IP IW IQs IQ IM IG IYi IQsY : Type}
    (ωP : IP → RWalk hD RW) (bP : IP → ℝ) (KP : IP → Quad S N → F1 →L[ℂ] F1)
    (ωW : IW → RWalk hD RW) (bW : IW → ℝ) (KW : IW → Quad S N → E3 →L[ℂ] F1)
    (ωQs : IQs → RWalk hD RW) (bQs : IQs → ℝ) (KQs : IQs → Quad S N → E →L[ℂ] F1)
    (ωQ : IQ → RWalk hD RW) (bQ : IQ → ℝ) (KQ : IQ → Quad S N → F1 →L[ℂ] E)
    (ωM : IM → RWalk hD RW) (bM : IM → ℝ) (KM : IM → Quad S N → E →L[ℂ] E)
    (ωG : IG → RWalk hD RW) (bG : IG → ℝ) (KG : IG → Quad S N → F1 →L[ℂ] F1)
    (ωYi : IYi → RWalk hD RW) (bYi : IYi → ℝ) (KYi : IYi → Quad S N → E →L[ℂ] E)
    (ωQsY : IQsY → RWalk hD RW) (bQsY : IQsY → ℝ) (KQsY : IQsY → Quad S N → E →L[ℂ] F1),
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 Cπ 1 δπ ωP bP KP →
    IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 Cπ 1 δπ ωW bW KW →
    IsWalkFamily G (dataKind S) sourceKind1 𝔔 Clf 0 (δ₀ / 4) ωQs bQs KQs →
    IsWalkFamily G (fieldKind1 β) (dataKind S) 𝔔 Clf 1 (δ₀ / 4) ωQ bQ KQ →
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CXinv (-2) (δD / 8) ωM bM KM →
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔Y Bw' 1 (δ₀ / 4) ωG bG KG →
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔Y Cinv (-2) (θΓ / 8) ωYi bYi KYi →
    IsWalkFamily G (dataKind S) sourceKind1 𝔔Y Clf 0 (δ₀ / 4) ωQsY bQsY KQsY →
    (∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → KG ι Φ = KG ι Φ') →
    (∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → KYi ι Φ = KYi ι Φ') →
    (∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → KQsY ι Φ = KQsY ι Φ') →
  let JH := {t : IP × IQs × IM // (ωP t.1).Linked (ωQs t.2.1) ∧ (ωQs t.2.1).Linked (ωM t.2.2)}
  let KH := fun (t : JH) (Φ : Quad S N) => (KP t.1.1 Φ).comp ((KQs t.1.2.1 Φ).comp (KM t.1.2.2 Φ))
  let JH0 := {t : IG × IQsY × IYi // (ωG t.1).Linked (ωQsY t.2.1) ∧ (ωQsY t.2.1).Linked (ωYi t.2.2)}
  let KH0 := fun (t : JH0) (Φ : Quad S N) => (KG t.1.1 Φ).comp ((KQsY t.1.2.1 Φ).comp (KYi t.1.2.2 Φ))
  let JT := {t : IM × IQ × IW // (ωM t.1).Linked (ωQ t.2.1) ∧ (ωQ t.2.1).Linked (ωW t.2.2)}
  let KT := fun (t : JT) (Φ : Quad S N) => (KM t.1.1 Φ).comp ((KQ t.1.2.1 Φ).comp (KW t.1.2.2 Φ))
  -- (i)
  (∃ ωH : JH → RWalk hD RW,
    (∀ t, (ωH t).cubes = (ωP t.1.1).cubes ++ (ωQs t.1.2.1).cubes ++ (ωM t.1.2.2).cubes) ∧
    (∃ bH : JH → ℝ, IsWalkFamily G (dataKind S) (fieldKind1 β) 𝔔 CH (-1) (δD / 2 ^ 5) ωH bH KH) ∧
    ∀ (Φ : Quad S N) (Pop : F1 →L[ℂ] F1) (Qsop : E →L[ℂ] F1) (Mop' : E →L[ℂ] E), Admissible hD RW 𝔔 Set.univ Φ →
      IsWalkExpansion KP Φ Pop → IsWalkExpansion KQs Φ Qsop → IsWalkExpansion KM Φ Mop' →
      IsWalkExpansion KH Φ (Pop.comp (Qsop.comp Mop'))) ∧
  -- (ii)
  (∃ ωH0 : JH0 → RWalk hD RW,
    (∀ t, (ωH0 t).cubes = (ωG t.1.1).cubes ++ (ωQsY t.1.2.1).cubes ++ (ωYi t.1.2.2).cubes) ∧
    (∃ bH0 : JH0 → ℝ, IsWalkFamily G (dataKind S) (fieldKind1 β) 𝔔Y CH0 (-1) (θΓ / 2 ^ 5) ωH0 bH0 KH0) ∧
    (∀ t (Φ Φ' : Quad S N), Φ.U = Φ'.U → KH0 t Φ = KH0 t Φ') ∧
    ∀ (Φ : Quad S N) (Gop : F1 →L[ℂ] F1) (Qsop : E →L[ℂ] F1) (Yiop : E →L[ℂ] E), Admissible hD RW 𝔔Y Set.univ Φ →
      IsWalkExpansion KG Φ Gop → IsWalkExpansion KQsY Φ Qsop → IsWalkExpansion KYi Φ Yiop →
      IsWalkExpansion KH0 Φ (Gop.comp (Qsop.comp Yiop))) ∧
  -- (iii)
  (∃ ωT : JT → RWalk hD RW,
    (∀ t, (ωT t).cubes = (ωM t.1.1).cubes ++ (ωQ t.1.2.1).cubes ++ (ωW t.1.2.2).cubes) ∧
    (∃ bT : JT → ℝ, IsWalkFamily G (divKind β) (dataKind S) 𝔔 CT' 0 (δD / 2 ^ 4) ωT bT KT) ∧
    (∀ t Φ s (c : SequenceIndex.LBond S), cm c ∉ enl (ωT t).first.1 0 → KT t Φ s c = 0) ∧
    (∀ (Φ : Quad S N) (Mop' : E →L[ℂ] E) (Qop : F1 →L[ℂ] E) (Wop : E3 →L[ℂ] F1), Admissible hD RW 𝔔 Set.univ Φ →
      IsWalkExpansion KM Φ Mop' → IsWalkExpansion KQ Φ Qop → IsWalkExpansion KW Φ Wop →
      IsWalkExpansion KT Φ (Mop'.comp (Qop.comp Wop))) ∧
    -- (iv)
    ∃ ωΔ : JT → RWalk hD RW, (∀ t, (ωΔ t).cubes = doubledCubes (ωT t).cubes) ∧
      let KΔ := fun (t : JT) (Φ : Quad S N) =>
        LinearMap.toContinuousLinearMap (delta2w Φ.U (KT t Φ (Φ.K, Φ.ψ, Φ.p)))
      (∃ bΔ : JT → ℝ, IsWalkFamily G (fieldKind1 β) sourceKind1 𝔔 (CΔ' * CT' * γ) (-1) (δD / 2 ^ 6) ωΔ bΔ KΔ) ∧
      ∀ (Φ : Quad S N) (Top : E3 →L[ℂ] E), Admissible hD RW 𝔔 Set.univ Φ → IsWalkExpansion KT Φ Top →
        IsWalkExpansion KΔ Φ (LinearMap.toContinuousLinearMap (delta2w Φ.U (Top (Φ.K, Φ.ψ, Φ.p))))) ∧
  -- the transpose identity for the actual operators
  ∀ (D : Set Fine) (Φ : Quad S N) (ν : E) (A : F1),
    let Qa := Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U
    let Qsa := QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U
    dataFunctional ν (cinv (BlockFormDirichlet.piRet hG S (S.ef '' D)) (Qa ∘ₗ gpiD hG D Φ ∘ₗ Qsa) (Qa (gpiD hG D Φ A))) =
      2 * pairForm1 (aC S) (hpiD hG D Φ ν) A

end MinimiserWalks

/-! ### `lem:unit-objects`, `lem:unit-form-walks`, `lem:unit-inverse-walks` -/

section UnitWalks

open WalkLocal SequenceIndex MultiscaleAverages RetainedGauge RetainedUnit

variable [NeZero N]

open Classical in
/-- **`lem:unit-objects`** (core l. 10665), on a walk sequence `S` with a cube `□ ∈ 𝒟_n`: for the number `c_um > 0` of
`lem:unit-maps` (given), there are `c_av`, `C_av` (`lem:unit-local-field`) and `c_Γ ≤ c_av` with `(20 + C_av)c_Γ ≤ c_um`
(`def:unit-walks`) such that for a pair of `𝔔_Γ(□, 0)` (here: `𝐔 = e^{iA''}U₀` small on `□̃⁹` with `α + α₁ < c_Γ`)
`V^{(n)} = e^{iX}V` on the bonds of `T^{(n)}` whose blocks lie in `□̃⁹`, `‖X‖_∞ ≤ C_avα₁`, the plaquettes of `V` at most
`20α`, and `20α + ‖X‖_∞ ≤ c_um`, so that `lem:unit-maps` applies at the bonds `c'` of `T^{(n+1)}` with `Δ'_{c'} ⊂ □̃⁸`;
these include every bond whose box `Δ'_{c'}` meets the support of `h_□`. (That the maps are then defined, holomorphic,
covariant and bounded is `UnitMapsStatement` at these bonds.) -/
def UnitObjectsStatement (G : GaugeGroup N) : Prop :=
  ∀ L₀ : ℕ, 28 ≤ L₀ → ∀ cum : ℝ, 0 < cum →
  ∃ (cav Cav cGam : ℝ), 0 < cGam ∧ cGam ≤ cav ∧ 0 ≤ Cav ∧ (20 + Cav) * cGam ≤ cum ∧
  ∀ (S : SeqDom) (n : ℕ), S.L = L₀ → n ≤ S.k →
  ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (q : Cube S hM hR), (toDomainsDirichlet S hM hR hD).InD q → (q.1 : ℕ) = n →
  ∀ (U0 : Config N (SequenceAverages.N0 S)) (A'' : Form1 N (SequenceAverages.N0 S)) (α α₁ : ℝ),
    LatticeKappa.IsGField G U0 → 0 ≤ α → 0 ≤ α₁ → α + α₁ < cGam → SmallWith G S n (enl q 9) U0 A'' α α₁ →
  let blk := fun y : Site (nn (SequenceAverages.hS S) S.mT S.k n) => blockN S n y
  (∃ X : Fin 4 → Site (nn (SequenceAverages.hS S) S.mT S.k n) → Mat,
    (∀ μ y, blk y ⊆ enl q 9 → blk (y + unit _ μ) ⊆ enl q 9 →
      Vq (SequenceAverages.hS S) S.mT S.k (AverageHolo.moveC U0 A'') n μ y =
        expU (Complex.I • X μ y) * Vq (SequenceAverages.hS S) S.mT S.k U0 n μ y ∧
      X μ y ∈ G.lieC ∧ ‖X μ y‖ ≤ Cav * α₁) ∧
    (∀ μ ν y, blk y ⊆ enl q 9 → blk (y + unit _ μ) ⊆ enl q 9 → blk (y + unit _ ν) ⊆ enl q 9 →
      blk (y + unit _ μ + unit _ ν) ⊆ enl q 9 →
      hs (((plaq (Vq (SequenceAverages.hS S) S.mT S.k U0 n) μ ν y : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) - 1) ≤ 20 * α) ∧
    20 * α + Cav * α₁ ≤ cum) ∧
  ∀ y : Site (nn (SequenceAverages.hS S) S.mT S.k n),
    let box := ⋃ z ∈ DeltaP y (SequenceAverages.hS S), blk z
    (∃ x ∈ box, hWDir S hM hR hD q x ≠ 0) → box ⊆ enl q 8

open Classical in
/-- **`lem:unit-form-walks`** (core l. 10673), in the setting of `def:unit-walks` (the frame of `UnitLatticeVStatement`:
the step `S → n + 1`, the walk sequence `T` = the old sequence with the block size `M_w`), for `S ⊂ 𝖻^*(𝒪)`: there are
`C_U`, `δ_U > 0` (`δ_U = θ_Γ/16`; `L`, `G`) and the local domains `𝔔_Γ` with
(i) a family `(Γ_ι)` on `𝔔_Γ` from data to data with `(C_U, 0, δ_U)`, independent of the second entry, radii `0` and `R_X`,
outputs vanishing off `S` and inputs read on `S`, which at every pair `(𝐔, 0)` on `T^{(0)}` admissible for `𝔔_Γ` as in
`thm:walks` (the objects of `def:unit-form` existing) is an expansion of `Γ_S(𝐔, 0)`, with
`‖Γ_ι[c, c']Z‖ ≤ b_ιe^{-δ_Ud_{ω(ι)}(c₋, c'₋)}‖Z‖`;
(ii) for `□ ∈ 𝒟_n`, `I^U_□ = {ι | X(ω(ι)) ⊂ □̃^{K_Γ}}`, `K_Γ = R_W - 20L`, `x ≥ 0`, `F^U_□ = 1_{S_□}(x + Σ_{I^U_□}Γ_ι)1_{S_□}` is
defined, local, holomorphic and covariant at the admissible pairs on `□̃^{K_Γ}`; if `S_□ ≠ ∅`, the terms `ι ∉ I^U_□`
satisfy `eq:unit-long-terms` on `S_□`, and at the pairs of (i) `E^U_□ = 1_{S_□}(x + Γ_S)1_{S_□} - F^U_□` satisfies
`eq:unit-truncation`. -/
def UnitFormWalksStatement {G : GaugeGroup N} (hG : G.LieInput) : Prop :=
  ∀ (R₀ : SeqDom) {rM : ℝ}, 28 ≤ R₀.L → 0 < rM →
  ∃ (ccube cE cGam aw CU δU : ℝ) (RX RW mw : ℕ), 0 < ccube ∧ 0 < cE ∧ 0 < cGam ∧ 0 < aw ∧ 0 ≤ CU ∧ 0 < δU ∧
  ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → S.Ω (n + 2) = ∅ → 10 * S.L ^ S.mM < S.L ^ S.mT →
    (hmw : mw ≤ S.mM) → (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM →
  ∀ (hC : RetainedBaseCells (oldSeq S n) mw),
  let T := retainedBaseReblock (oldSeq S n) mw hmw hC
  ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R) {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD),
    SFBounds.WideDom T (T.ef ⁻¹' ΩD) →
  ∀ Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)), Sb ⊆ bStarO S n →
  let 𝔔 := QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam
  let E := LBond T → Mat
  let R := restrS S n Sb
  let good := fun Φ : Quad T N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G T ΩD aw Φ.U
  let goodσ := fun (Φ : Quad T N) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) =>
    σ.Vref = Vq (hS S) S.mT S.k Φ.U n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧ (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)
  let Mw : ℝ := (T.L : ℝ) ^ T.mM
  let KΓ := RW - 20 * T.L
  ∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad T N → E →L[ℂ] E),
    -- (i)
    IsWalkFamily G (dataKind T) (dataKind T) 𝔔 CU 0 δU ω b K ∧
    (∀ ι (Φ Φ' : Quad T N), Φ.U = Φ'.U → K ι Φ = K ι Φ') ∧
    (∀ ι, ∀ c ∈ (ω ι).cubes, c.2 = 0 ∨ c.2 = RX) ∧
    (∀ ι Φ, R.comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp R = K ι Φ) ∧
    (∀ Φ, good Φ → (∃ σ, goodσ Φ σ) ∧
      ∀ σ, goodσ Φ σ → IsWalkExpansion K Φ (GammaS hG S n ΩD Φ.U 0 σ Sb)) ∧
    (∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ c c' Z,
      ‖entry (K ι Φ) c c' Z‖ ≤ b ι * Real.exp (-(δU * (ω ι).dist (cm c) (cm c'))) * ‖Z‖) ∧
    -- (ii)
    ∀ q : Cube T hM hR, (toDomainsDirichlet T hM hR hD).InD q → (q.1 : ℕ) = n →
      let Sq := {c : LBond T | (∃ b ∈ Sb, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1) ∧
        cm c ∈ enl q 0}
      let Iq := {ι : I | (ω ι).X ⊆ enl q KΓ}
      ∀ x : ℝ, 0 ≤ x →
      let F := fun Φ : Quad T N => (restrBonds Sq).comp
        (((x : ℂ) • ContinuousLinearMap.id ℂ E + ∑' ι : Iq, K ι.1 Φ).comp (restrBonds Sq))
      (∀ Φ, Admissible hD RW 𝔔 (enl q KΓ) Φ → Summable fun ι : Iq => K ι.1 Φ) ∧
      (∀ Φ Φ', Φ.EqOn Φ' (enl q KΓ) → F Φ = F Φ') ∧
      (∀ (U : Config N (SequenceAverages.N0 T)) v, Admissible hD RW 𝔔 (enl q KΓ) (Quad.move U v) →
        AnalyticAt ℂ (fun v' => F (Quad.move U v')) v) ∧
      (∀ Φ (u : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, u x ∈ G.complexified) →
        Admissible hD RW 𝔔 (enl q KΓ) Φ →
        Admissible hD RW 𝔔 (enl q KΓ) (Φ.gauge u) → ∀ f,
          F (Φ.gauge u) ((dataKind T).act u f) = (dataKind T).act u (F Φ f)) ∧
      (Sq.Nonempty → ∀ ι, ι ∉ Iq → ∀ Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ c ∈ Sq, ∀ c' ∈ Sq, ∀ Z,
        ‖entry (K ι Φ) c c' Z‖ ≤ b ι * Real.exp (-(11 * δU * Mw)) *
          Real.exp (-(δU / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖) ∧
      ∀ Φ, good Φ → ∀ σ, goodσ Φ σ →
        let Aq := (restrBonds Sq).comp (((x : ℂ) • R + GammaS hG S n ΩD Φ.U 0 σ Sb).comp (restrBonds Sq))
        ∀ c ∈ Sq, ∀ c' ∈ Sq, ∀ Z, ‖entry Aq c c' Z - entry (F Φ) c c' Z‖ ≤
          countND RW * CU * Real.exp (-(11 * δU * Mw)) *
          Real.exp (-(δU / 2 * T.dF (cm c) (cm c'))) * ‖Z‖

open Classical in
/-- **`lem:unit-inverse-walks`** (core l. 10740), in the setting of `lem:unit-form-walks`, with the numbers
`eq:unit-inverse-constants` (from `C_U`, `δ_U`, `γ_f` of `lem:unit-form-trivial`, `C_h`) under
`eq:unit-inverse-conditions`, `c'_Γ = c_Γ/(2t₀C_E)`, `𝔔'_Γ = 𝔔'_Γ(c'_Γ)`: for `S ⊂ 𝖻^*(𝒪)` and `x ∈ [0, γ_r]`, with the
family `(Γ_ι)` of `lem:unit-form-walks`(i) (here: any family with its properties (i), (ii)):
(i) for `□ ∈ 𝒟_n` with `S_□ ≠ ∅` and the pairs on `□̃^{R_W+9}` admissible for `𝔔'_Γ`, `F^U_□` is invertible on the functions on
`S_□`, `re Σ_{c ∈ S_□}tr(μ(c)^*(F^U_□μ)(c)) ≥ ¾γ_f‖μ‖₂²` (`𝔤^c`-valued `μ`), and `Γ^U_□ = (F^U_□)^{-1}1_{S_□}` has
`‖Γ^U_□[c, c']Z‖ ≤ 2√Nγ_f^{-1}e^{-θ_Ud(c₋, c'₋)}‖Z‖`;
(ii) `h̄_□Γ^U_□h̄_□` and `Γ^U_□h̄_□` with the walks `((□, R_W))` are families on `𝔔'_Γ` with `(C^U_Γ, 0, θ_U)`, continuous in `x`;
(iii) the terms `-[Γ_ι, h̄_□]Γ^U_□h̄_□` and `-h̄_□1_{S_□}Γ_ι1_{S_□}Γ^U_□h̄_□` (`ι ∉ I^U_□`) form a family `(Θ^U_κ)` with
`(θ^U_Θ, 0, θ_U/2)` (as `lem:parametrix-walks`(i), instantiated);
(iv) if `c₁(½, θ_U/4)N''θ^U_Θ ≤ ½`, there is a family on `𝔔'_Γ` with `(C^U_inv, 0, θ_U/8)`, continuous in `x`, and at every
pair `(𝐔, 0)` on `T^{(0)}` admissible for `𝔔'_Γ` as in `thm:walks`, `‖Γ_S(𝐔, 0)‖ ≤ γ_r - 1`, `x + Γ_S(𝐔, 0)` is invertible on
the functions on `S`, and the family is an expansion of its inverse.
Parts (ii), (iii) are the hypotheses (c) and the conclusion (i) of `lem:parametrix-walks` for this instance; the
statement records (i) and (iv) explicitly and (ii) as the two families. -/
def UnitInverseWalksStatement {G : GaugeGroup N} (hG : G.LieInput) : Prop :=
  ∀ (R₀ : SeqDom) {rM : ℝ}, 28 ≤ R₀.L → 0 < rM →
  ∃ (ccube cE CE cGam aw CU δU γf Ch : ℝ) (RX RW mw : ℕ), 0 < ccube ∧ 0 < cE ∧ 0 < CE ∧ 0 < cGam ∧ 0 < aw ∧
    0 ≤ CU ∧ 0 < δU ∧ 0 < γf ∧ 1 ≤ Ch ∧
  ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → S.Ω (n + 2) = ∅ → 10 * S.L ^ S.mM < S.L ^ S.mT →
    (hmw : mw ≤ S.mM) → (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM →
  ∀ (hC : RetainedBaseCells (oldSeq S n) mw),
  let T := retainedBaseReblock (oldSeq S n) mw hmw hC
  ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R) {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD),
    SFBounds.WideDom T (T.ef ⁻¹' ΩD) →
  let c1 := fun (α δ : ℝ) => (T.toContSeq).c1 α δ
  let ND := countND RW
  let Mw : ℝ := (T.L : ℝ) ^ T.mM
  let γr := max (4 * Real.sqrt N * ND * CU * c1 (1 / 2) (2 * δU) + 1) (2 * c1 (1 / 2) (δU / 2) * countN2 T.L RW * CU)
  let κU := Real.sqrt N * ND * CU + γr
  let t0 := 64 * Real.sqrt N * ND * CU * c1 (1 / 2) δU / γf
  let θU := min (δU / 4) (γf * δU / (24 * κU * c1 (1 / 2) (δU / 2)))
  let CΓU := 8 * Real.sqrt N / γf
  let CinvU := CΓU * (1 + c1 (1 / 4) (θU / 4))
  let θΘU := 4 * c1 (1 / 4) θU * countN2 T.L RW * Ch * T.L * CU * CΓU * ((δU * Mw)⁻¹ + Real.exp (-(11 * δU * Mw)))
  4 * Real.sqrt N * ND * CU * c1 (1 / 2) (δU / 2) * Real.exp (-(11 * δU * Mw)) ≤ γf / 8 →
  let cGam' := cGam / (2 * t0 * CE)
  let 𝔔' := QGam' (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam'
  ∀ Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)), Sb ⊆ bStarO S n →
  let E := LBond T → Mat
  let R := restrS S n Sb
  let good := fun Φ : Quad T N => Admissible hD RW 𝔔' Set.univ Φ ∧ WalkConfig G T ΩD aw Φ.U
  let goodσ := fun (Φ : Quad T N) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) =>
    σ.Vref = Vq (hS S) S.mT S.k Φ.U n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧ (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)
  let Sq := fun q : Cube T hM hR => {c : LBond T |
    (∃ b ∈ Sb, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1) ∧ cm c ∈ enl q 0}
  let hbar := fun q : Cube T hM hR => LinearMap.toContinuousLinearMap
    (LinearMap.pi fun c => (((hWDir T hM hR hD q (cm c) : ℝ) : ℂ)) • (LinearMap.proj c : E →ₗ[ℂ] Mat))
  ∀ {I : Type} (ωΓ : I → RWalk hD RW) (bΓ : I → ℝ) (KΓ' : I → Quad T N → E →L[ℂ] E),
    IsWalkFamily G (dataKind T) (dataKind T) (QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam) CU 0 δU ωΓ bΓ KΓ' →
    (∀ Φ, good Φ → ∀ σ, goodσ Φ σ → IsWalkExpansion KΓ' Φ (GammaS hG S n ΩD Φ.U 0 σ Sb)) →
  let Iq := fun q : Cube T hM hR => {ι : I | (ωΓ ι).X ⊆ enl q (RW - 20 * T.L)}
  let F := fun (q : Cube T hM hR) (x : ℝ) (Φ : Quad T N) => (restrBonds (Sq q)).comp
    (((x : ℂ) • ContinuousLinearMap.id ℂ E + ∑' ι : Iq q, KΓ' ι.1 Φ).comp (restrBonds (Sq q)))
  -- (i)
  (∃ ΓU : Cube T hM hR → ℝ → Quad T N → E →L[ℂ] E,
    (∀ q x Φ, (toDomainsDirichlet T hM hR hD).InD q → (q.1 : ℕ) = n → (Sq q).Nonempty → x ∈ Set.Icc 0 γr →
      Admissible hD RW 𝔔' (enl q (RW + 9)) Φ →
      (F q x Φ).comp (ΓU q x Φ) = restrBonds (Sq q) ∧ (ΓU q x Φ).comp (F q x Φ) = restrBonds (Sq q) ∧
      ΓU q x Φ = (ΓU q x Φ).comp (restrBonds (Sq q)) ∧
      (∀ μ : E, (∀ c, μ c ∈ G.lieC) → (∀ c, c ∉ Sq q → μ c = 0) →
        3 / 4 * γf * ∑ c, ‖μ c‖ ^ 2 ≤ (∑ c ∈ Finset.univ.filter (· ∈ Sq q),
          ntr ((μ c).conjTranspose * F q x Φ μ c)).re) ∧
      ∀ c c' Z, ‖entry (ΓU q x Φ) c c' Z‖ ≤ 2 * Real.sqrt N / γf * Real.exp (-(θU * T.dF (cm c) (cm c'))) * ‖Z‖) ∧
    -- (ii)
    let Dq := {q : Cube T hM hR // (toDomainsDirichlet T hM hR hD).InD q ∧ (q.1 : ℕ) = n}
    ∀ ω₁ : Dq → RWalk hD RW, (∀ q, (ω₁ q).cubes = [(q.1, RW)]) →
      ∀ x ∈ Set.Icc (0 : ℝ) γr,
      (∃ b₁ : Dq → ℝ, IsWalkFamily G (dataKind T) (dataKind T) 𝔔' CΓU 0 θU ω₁ b₁
        (fun q Φ => (hbar q.1).comp ((ΓU q.1 x Φ).comp (hbar q.1)))) ∧
      (∃ b₂ : Dq → ℝ, IsWalkFamily G (dataKind T) (dataKind T) 𝔔' CΓU 0 θU ω₁ b₂
        (fun q Φ => (ΓU q.1 x Φ).comp (hbar q.1))) ∧
      ∀ (q : Dq) Φ, ContinuousOn (fun x => ΓU q.1 x Φ) (Set.Icc 0 γr)) ∧
  -- (iv)
  ((T.toContSeq).c1 (1 / 2) (θU / 4) * countN2 T.L RW * θΘU ≤ 1 / 2 →
    ∃ (J : Type) (ω : J → RWalk hD RW) (b : J → ℝ) (K : ℝ → J → Quad T N → E →L[ℂ] E),
      (∀ x ∈ Set.Icc (0 : ℝ) γr, IsWalkFamily G (dataKind T) (dataKind T) 𝔔' CinvU 0 (θU / 8) ω b (K x)) ∧
      (∀ j Φ, ContinuousOn (fun x => K x j Φ) (Set.Icc 0 γr)) ∧
      ∀ Φ, good Φ → ∀ σ, goodσ Φ σ →
        ‖GammaS hG S n ΩD Φ.U 0 σ Sb‖ ≤ γr - 1 ∧
        ∀ x ∈ Set.Icc (0 : ℝ) γr, ∃ Inv : E →L[ℂ] E,
          ((x : ℂ) • R + GammaS hG S n ΩD Φ.U 0 σ Sb).comp Inv = R ∧
          Inv.comp ((x : ℂ) • R + GammaS hG S n ΩD Φ.U 0 σ Sb) = R ∧ Inv = R.comp (Inv.comp R) ∧
          IsWalkExpansion (K x) Φ Inv)

end UnitWalks

/-! ### `lem:unit-second-entry` -/

section SecondEntry

open WalkLocal SequenceIndex MultiscaleAverages RetainedGauge RetainedUnit SFBounds SequenceOperators PairConcrete
  ConcretePairing CompressedInverse

variable [NeZero N]

/-- `𝒫 = I - D_𝐔λ` with the gauge function of the Dirichlet domain (`lamD`). -/
def pcalD {G : GaugeGroup N} (hG : G.LieInput) (D : Set Fine) (Φ : Quad S N) :
    Module.End ℂ (Form1 N (SequenceAverages.N0 S)) :=
  1 - D0L (aC S) Φ.U ∘ₗ lamD hG D Φ

/-- `𝒫^T = I - D_𝐔R_DG'D^*_𝐔` with the operators of the Dirichlet domain. -/
def pcalTD {G : GaugeGroup N} (hG : G.LieInput) (D : Set Fine) (Φ : Quad S N) :
    Module.End ℂ (Form1 N (SequenceAverages.N0 S)) :=
  1 - D0L (aC S) Φ.U ∘ₗ RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D ∘ₗ
    Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D ∘ₗ Ds1L (aC S) Φ.U

/-- `Δ^{(2)}`, `⟨A, Δ^{(2)}A⟩ = 2⟨H𝖢^{(2)}(A), 𝐉⟩`, with `H = hpiD`. -/
def delta2D {G : GaugeGroup N} (hG : G.LieInput) (D : Set Fine) (Φ : Quad S N) :
    Module.End ℂ (Form1 N (SequenceAverages.N0 S)) :=
  symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S))
    ((C2 S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U).compr₂
      (((pairForm1 (aC S)).flip Φ.J) ∘ₗ ((2 : ℂ) • hpiD hG D Φ)))

/-- `G₁ = (Δ_𝖺 - Δ'_π - Δ^{(2)}_π)^{-1}`, `Δ^{(2)}_π = 𝒫^TΔ^{(2)}𝒫`, with the Dirichlet domain. -/
def g1D {G : GaugeGroup N} (hG : G.LieInput) (D : Set Fine) (Φ : Quad S N) :
    Module.End ℂ (Form1 N (SequenceAverages.N0 S)) :=
  cinv (piF1 hG D) (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (aC_ne S) - deltaPiD hG D Φ -
    pcalTD hG D Φ ∘ₗ delta2D hG D Φ ∘ₗ pcalD hG D Φ)

open Classical in
/-- **`lem:unit-second-entry`** (core l. 10774), in the settings of `lem:minimiser-walks` and `lem:unit-inverse-walks`(iv)
(the frame of `UnitLatticeVStatement`), with `𝔔_{ΓX}` (`QGamX`) and `δ_I = 2^{-24}min{δ_D, θ_U}`: there are `C_I`, `γ_U`
(`L`, `G`, `β`) such that for `γ ≤ γ_U`, `S ⊂ 𝖻^*(𝒪)`, `x ∈ [0, γ_r]`, and the families of `G` and of `𝔰 ↦ Gf_𝔰` (inputs with
the constants `(B'_w, 1, ·)`, expansions of the actual operators):
(i) there are further families `O`, `O'` with `(C_Iγ, 1, δ_I)` such that the unions with the families of `G`, `𝔰 ↦ Gf_𝔰` are
families with `(C_I, 1, δ_I)` (sources resp. sources in divergence form to fields), and at every quadruple on `T^{(0)}`
admissible for `𝔔_{ΓX}` as in `thm:walks`, `Δ_𝖺 - Δ'_π - Δ^{(2)}_π` is invertible, the unions are expansions of `G₁` and
`𝔰 ↦ G₁f_𝔰`, and `O`, `O'` of `G₁ - G` and `𝔰 ↦ (G₁ - G)f_𝔰`;
(ii) a family data to data with `(C_Iγ, 0, δ_I)`, outputs vanishing off `S`, inputs read on `S`, an expansion of
`Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)` (`𝐉 = D^*_𝐔K + D_𝐔ψ + p`), whose norm is at most `½`;
(iii) a family data to data with `(2C^U_inv, 0, δ_I)`, continuous in `x`, an expansion of `(x + Γ_S(𝐔, 𝐉))^{-1}`, the operator
being invertible there. -/
def UnitSecondEntryStatement {G : GaugeGroup N} (hG : G.LieInput) : Prop :=
  ∀ (R₀ : SeqDom) {rM : ℝ}, 28 ≤ R₀.L → 0 < rM → ∀ β : ℝ, 0 < β → β < 1 →
  ∃ (ccube cE cGam cGam' aw CI γU γr Bw' δI CinvU : ℝ) (RX RW mw : ℕ),
    0 < ccube ∧ 0 < cE ∧ 0 < cGam ∧ 0 < cGam' ∧ cGam' ≤ cGam ∧ 0 < aw ∧ 0 ≤ CI ∧ 0 < γU ∧ 0 < γr ∧ 0 ≤ Bw' ∧
    0 < δI ∧ 0 ≤ CinvU ∧
  ∀ γ : ℝ, 0 < γ → γ ≤ γU →
  ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → S.Ω (n + 2) = ∅ → 10 * S.L ^ S.mM < S.L ^ S.mT →
    (hmw : mw ≤ S.mM) → (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM →
  ∀ (hC : RetainedBaseCells (oldSeq S n) mw),
  let T := retainedBaseReblock (oldSeq S n) mw hmw hC
  ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R) {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD),
    SFBounds.WideDom T (T.ef ⁻¹' ΩD) →
  ∀ Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)), Sb ⊆ bStarO S n →
  let 𝔔 := QGamX (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β
  let D := T.ef ⁻¹' ΩD
  let E := LBond T → Mat
  let F1 := Form1 N (SequenceAverages.N0 T)
  let E3 := Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)
  let R := restrS S n Sb
  let good := fun Φ : Quad T N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G T ΩD aw Φ.U
  let goodσ := fun (Φ : Quad T N) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) =>
    σ.Vref = Vq (hS S) S.mT S.k Φ.U n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧ (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)
  let Gv := fun Φ : Quad T N => GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (aC_ne T)
  ∀ {IW IW' : Type} (ωW : IW → RWalk hD RW) (bW : IW → ℝ) (KW : IW → Quad T N → F1 →L[ℂ] F1)
    (ωW' : IW' → RWalk hD RW) (bW' : IW' → ℝ) (KW' : IW' → Quad T N → E3 →L[ℂ] F1),
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 Bw' 1 δI ωW bW KW →
    IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 Bw' 1 δI ωW' bW' KW' →
    (∀ Φ, good Φ → IsWalkExpansion KW Φ (LinearMap.toContinuousLinearMap (Gv Φ))) →
    (∀ Φ, good Φ → IsWalkExpansion KW' Φ (LinearMap.toContinuousLinearMap (Gv Φ ∘ₗ fSource Φ.U))) →
  -- (i)
  (∃ (IO IO' : Type) (ωO : IO → RWalk hD RW) (bO : IO → ℝ) (KO : IO → Quad T N → F1 →L[ℂ] F1)
      (ωO' : IO' → RWalk hD RW) (bO' : IO' → ℝ) (KO' : IO' → Quad T N → E3 →L[ℂ] F1),
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (CI * γ) 1 δI ωO bO KO ∧
    IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 (CI * γ) 1 δI ωO' bO' KO' ∧
    (∃ b : IW ⊕ IO → ℝ, IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 CI 1 δI (Sum.elim ωW ωO) b
      (Sum.elim KW KO)) ∧
    (∃ b : IW' ⊕ IO' → ℝ, IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 CI 1 δI (Sum.elim ωW' ωO') b
      (Sum.elim KW' KO')) ∧
    ∀ Φ, good Φ →
      IsUnit (ckern (piF1 hG D) (DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (aC_ne T) -
        deltaPiD hG D Φ - pcalTD hG D Φ ∘ₗ delta2D hG D Φ ∘ₗ pcalD hG D Φ)) ∧
      IsWalkExpansion (Sum.elim KW KO) Φ (LinearMap.toContinuousLinearMap (g1D hG D Φ)) ∧
      IsWalkExpansion (Sum.elim KW' KO') Φ (LinearMap.toContinuousLinearMap (g1D hG D Φ ∘ₗ fSource Φ.U)) ∧
      IsWalkExpansion KO Φ (LinearMap.toContinuousLinearMap (g1D hG D Φ - Gv Φ)) ∧
      IsWalkExpansion KO' Φ (LinearMap.toContinuousLinearMap ((g1D hG D Φ - Gv Φ) ∘ₗ fSource Φ.U))) ∧
  -- (ii)
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad T N → E →L[ℂ] E),
    IsWalkFamily G (dataKind T) (dataKind T) 𝔔 (CI * γ) 0 δI ω b K ∧
    (∀ ι Φ, R.comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp R = K ι Φ) ∧
    ∀ Φ, good Φ → ∀ σ, goodσ Φ σ →
      IsWalkExpansion K Φ (GammaS hG S n ΩD Φ.U Φ.J σ Sb - GammaS hG S n ΩD Φ.U 0 σ Sb) ∧
      ‖GammaS hG S n ΩD Φ.U Φ.J σ Sb - GammaS hG S n ΩD Φ.U 0 σ Sb‖ ≤ 1 / 2) ∧
  -- (iii)
  ∃ (J : Type) (ω : J → RWalk hD RW) (b : J → ℝ) (K : ℝ → J → Quad T N → E →L[ℂ] E),
    (∀ x ∈ Set.Icc (0 : ℝ) γr, IsWalkFamily G (dataKind T) (dataKind T) 𝔔 (2 * CinvU) 0 δI ω b (K x)) ∧
    (∀ j Φ, ContinuousOn (fun x => K x j Φ) (Set.Icc 0 γr)) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ Φ, good Φ → ∀ σ, goodσ Φ σ → ∃ Inv : E →L[ℂ] E,
      ((x : ℂ) • R + GammaS hG S n ΩD Φ.U Φ.J σ Sb).comp Inv = R ∧
      Inv.comp ((x : ℂ) • R + GammaS hG S n ΩD Φ.U Φ.J σ Sb) = R ∧ Inv = R.comp (Inv.comp R) ∧
      IsWalkExpansion (K x) Φ Inv

end SecondEntry

/-! ### `lem:space-admissible` -/

section SpaceAdmissible

open WalkLocal SequenceIndex RetainedUnit RetainedSmallField LatticePaths SequenceOperators RetainedVariational
  RetainedGauge

variable [NeZero N]

open Classical in
/-- **`lem:space-admissible`** (core l. 11119), in the setting of `lem:unit-second-entry` (the step `S` with
`𝒪 = Ω_{n+1}`, the walk sequence `T`), with `𝔔_{ΓX}` formed with numbers `0 < c'_Γ ≤ c_Γ ≤ c_E ≤ c_cube ≤ 1/48` and `γ > 0`
(any such numbers, as in `LayerPairVIStatement`): for a union `Z ⊂ 𝒪` of cubes of `π_{n+1}`, `α₀, α₁, γ₀ > 0`, `B_r ≥ 1` with
`4MB_rα₀ + 2α₁ < Lc'_Γ`, `7γ₀ < γ`, and a pair `(𝐔, 𝐉)` on the bonds of `Z` satisfying (i)–(iii) of `def:pair-space` at scale
`n + 1` (`𝐔 = e^{ia₀A'}U`, the forms `K`, `ψ`, `p` of `def:local-divergence-form` for `𝐉`), with
`p'' = p + (D^*_U - D^*_𝐔)K + (D_U - D_𝐔)ψ` at the interior bonds of `Z` and `0` elsewhere: `(𝐔, K, ψ, p'')` is admissible for
`𝔔_{ΓX}` on `Z⁻` (the points of `Z` at the distance `≥ a₀` from its complement), hence for `𝔔_X`; and `q_t` (`Quad.mix`) is
admissible for `𝔔_{ΓX}` on `Z⁻` if `4MB_rα₀ + 2(1 + |t|)α₁ < Lc'_Γ` and `7(1 + |t|)γ₀ < γ`. -/
def SpaceAdmissibleStatement (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L →
  ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → S.Ω (n + 2) = ∅ → (mw RW : ℕ) → (hmw : mw ≤ S.mM) →
    (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM →
  ∀ (hC : RetainedBaseCells (oldSeq S n) mw),
  let T := retainedBaseReblock (oldSeq S n) mw hmw hC
  ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R) {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD),
  ∀ (ccube cE cGam cGam' γ β : ℝ) (RX : ℕ), 0 < cGam' → cGam' ≤ cGam → cGam ≤ cE → cE ≤ ccube → ccube ≤ 1 / 48 →
    0 < γ → 0 < β → β < 1 →
  let 𝔔 := QGamX (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β
  let 𝔔X := QX (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β
  ∀ (Z : Set (Tor (ellT S.L S.mT))), Z ⊆ S.Ω (n + 1) → IsCubeUnion S (gridSide S (S.L ^ S.mM) (n + 1)) Z →
  ∀ (α₀ α₁ γ₀ Br βd : ℝ), 0 < α₀ → 0 < α₁ → 0 < γ₀ → 1 ≤ Br → 0 < βd →
    4 * (S.L : ℝ) ^ S.mM * Br * α₀ + 2 * α₁ < S.L * cGam' → 7 * γ₀ < γ →
  ∀ (q : PairOn (N := N) S Z) (U : SupportedConfig S (fineSet S Z) N) (A' : XBonds S Z → Mat)
    (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)),
  let j := n + 1
  let Ur := supportedConfigValue S (fineSet S Z) U
  -- (i)–(iii) of `def:pair-space`
  (∀ b, q.2 b ∈ G.lieC) → (∀ b, q.1 b = expU ((Complex.I * PairConcrete.aC S) • A' b) * U b) →
  (∀ b, U b ∈ G.carrier) →
  (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Z) μ ν x →
    hs ((plaq Ur μ ν x : Mat) - 1) ≤ α₀ * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2) →
  (∀ B : CoverGridBox, PairBox S Z j B → BoxGauge (G := G) S Ur j B (boxSide S j B / sp S.L S.k j * Br * α₀)) →
  (∀ b, A' b ∈ G.lieC) → sp S.L S.k j * sup1On S Z (formValue S Z A') ≤ α₁ →
  sp S.L S.k j ^ 2 * supGradOn S Z Ur (formValue S Z A') ≤ α₁ →
  (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Z) μ ν x →
    hs ((plaq (pairConfig S q) μ ν x : Mat) - 1) ≤ α₀ * (SequenceAverages.a0 S / sp S.L S.k j) ^ 2) →
  DivergenceFormsOn S hG βd Z Ur j γ₀ (formValue S Z q.2) K ψ p →
  let Ub := pairConfig S q
  let a := PairConcrete.aC S
  let p'' : Form1 N (SequenceAverages.N0 S) := fun μ x =>
    if IsInteriorBond S (fineSet S Z) μ x then
      p μ x + (Ds2 a Ur K μ x - Ds2 a Ub K μ x) + (D0 a Ur ψ μ x - D0 a Ub ψ μ x)
    else 0
  let Zm : Set (Site (SequenceAverages.N0 T)) :=
    {x | S.ef x ∈ Z ∧ ∀ y, y ∉ Z → SequenceAverages.a0 S ≤ dist (S.ef x) y}
  let Φ : Quad T N := ⟨Ub, K, ψ, p''⟩
  WalkFamilies.Admissible hD RW 𝔔 Zm Φ ∧ WalkFamilies.Admissible hD RW 𝔔X Zm Φ ∧
  ∀ t : ℂ, 4 * (S.L : ℝ) ^ S.mM * Br * α₀ + 2 * (1 + ‖t‖) * α₁ < S.L * cGam' → 7 * (1 + ‖t‖) * γ₀ < γ →
    WalkFamilies.Admissible hD RW 𝔔 Zm (Quad.mix (S := T) Ur (formValue S Z A') K ψ p'' t)

end SpaceAdmissible

/-! ### `lem:argument-admissible`(ii) -/

section ArgumentAdmissible

open WalkLocal SequenceIndex RetainedUnit RetainedSmallField LatticePaths SequenceOperators RetainedVariational
  RetainedGauge

variable [NeZero N]

/-- **The five numbers `eq:local-divergence-size` at each site** of `X`, formed with the unit `a(x)` of the layer of `x`
(and the scale of that layer), the Hölder quotients over the pairs with the first site `x`, at most `γ₀`
(`lem:argument-admissible`). -/
def LocalSizeAt (X : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (βd γ₀ : ℝ)
    (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) :
    Prop :=
  ∀ x ∈ fineSet S X,
    let a := vectorBlockSpacing S x
    let j := S.toDomSeq.sc x
    (∀ μ ν, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → a ^ 2 * ‖K μ ν x‖ ≤ γ₀) ∧
    a ^ 2 * holderNormOn S.L j U βd (fun q : Fin 4 × Fin 4 => K q.1 q.2)
      (fun q y y' => y = x ∧ q.1 ≠ q.2 ∧ pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) y y' ⊆ X) ≤ γ₀ ∧
    a ^ 2 * ‖ψ x‖ ≤ γ₀ ∧
    a ^ 2 * holderNormOn S.L j U βd (fun _ : Unit => ψ)
      (fun _ y y' => y = x ∧ pairBox S siteOffsets siteOffsets_nonempty y y' ⊆ X) ≤ γ₀ ∧
    ∀ μ, IsInteriorBond S (fineSet S X) μ x → a ^ 3 * ‖p μ x‖ ≤ γ₀

open Classical in
/-- **`lem:argument-admissible`(ii)** (core l. 20580). There are the numbers `c'₅`, `B'₂` of `prop:landau-variants` and
`M₁` such that: for a sequence `{Ω_i}_{i ≤ n}` (`S`, `Ω_{n+1} = ∅`) with the units `a(x)`, a union `Y^♯` of cubes of `π_n`,
a gauge field `U` with `eq:argument-regular` on `Y^{♯∼}` (`|U(∂p') - id| ≤ t(a₀/a(x))²` at the plaquettes, `‖J(U)(b)‖ ≤
ta(x)^{-3}` at the bonds all of whose plaquettes lie in `Y^{♯∼}`), `A'` with `a(x)‖A'(x)‖ + a(x)²‖∇_UA'(x)‖ ≤ n'` at the
sites of `Y^♯`, `𝐔 = e^{ia₀A'}U`, `𝐉 = D^*_UK + D_Uψ + p` at the interior bonds of `Y^♯` with `LocalSizeAt γ₀`, the second
sequence with the block size `M` and the walks of the block size `M_w` (the conditions of `def:parameter-operators`(i)),
and `p''` as in `lem:space-admissible`. Reading: the second sequence is the old sequence of the first (`oldSeq S n`, the
first sequence having its last domain at `n + 1`), the case of `lem:layer-pair`(vi); the core allows any
`Ω^♭_i ⊂ Ω_i`, which needs a sequence on the same lattice with other domains (to be added with group F if
`lem:regular-membership` uses it). Statement: with `𝔔_{ΓX}` of the second sequence (numbers
`0 < c'_Γ ≤ c_Γ ≤ c_E ≤ c_cube ≤ 1/48`, `γ`), `M_⋆^Γ = (2R_W + 20)LM_w + 2M₁`, and `eq:argument-admissible-step`, the quadruple
`(𝐔, K, ψ, p'')` is admissible for `𝔔_{ΓX}` on `Y^♯`; and under `eq:argument-admissible-family` so is `q_z`. -/
def ArgumentAdmissibleIIStatement (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 < B2' ∧
  ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → S.Ω (n + 2) = ∅ →
  ∀ (mw RW : ℕ) (hmw : mw ≤ S.mM), (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM →
  ∀ (hC : RetainedBaseCells (oldSeq S n) mw),
  let T := retainedBaseReblock (oldSeq S n) mw hmw hC
  ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R) {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD),
  ∀ (ccube cE cGam cGam' γ β : ℝ) (RX : ℕ), 0 < cGam' → cGam' ≤ cGam → cGam ≤ cE → cE ≤ ccube → ccube ≤ 1 / 48 →
    0 < γ → 0 < β → β < 1 →
  let 𝔔 := QGamX (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β
  ∀ (Ysh : Set (Tor (ellT S.L S.mT))), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Ysh →
  let Yt := tilde S (gridSide S (S.L ^ S.mM) n) Ysh
  let a := fun x : Site (SequenceAverages.N0 S) => vectorBlockSpacing S x
  ∀ (U : Config N (SequenceAverages.N0 S)) (A' : Form1 N (SequenceAverages.N0 S)) (K : Form2 N (SequenceAverages.N0 S))
    (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) (t n' γ₀ βd : ℝ),
    (∀ μ x, U μ x ∈ G.carrier) → (∀ μ x, A' μ x ∈ G.lieC) →
    -- `eq:argument-regular`
    (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Yt) μ ν x →
      hs ((plaq U μ ν x : Mat) - 1) ≤ t * (SequenceAverages.a0 S / a x) ^ 2) →
    (∀ μ x, IsInteriorBond S (fineSet S Yt) μ x → a x ^ 3 * ‖current (PairConcrete.aC S) hG U μ x‖ ≤ t) →
    (∀ x ∈ fineSet S Ysh, a x * ‖fun μ => A' μ x‖ +
      a x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U A' q x‖ ≤ n') →
    LocalSizeAt Ysh U βd γ₀ K ψ p →
  let Ub := AverageHolo.moveC U (PairConcrete.aC S • A')
  let aC := PairConcrete.aC S
  let p'' : Form1 N (SequenceAverages.N0 S) := fun μ x =>
    if IsInteriorBond S (fineSet S Ysh) μ x then
      p μ x + (Ds2 aC U K μ x - Ds2 aC Ub K μ x) + (D0 aC U ψ μ x - D0 aC Ub ψ μ x)
    else 0
  let Mstar : ℝ := (2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁
  let Φ : Quad T N := ⟨Ub, K, ψ, p''⟩
  Mstar * t ≤ c5' → 2 * (S.L : ℝ) ^ 2 * B2' * Mstar * t + (S.L : ℝ) ^ 2 * n' < cGam' →
    16 * (S.L : ℝ) ^ 3 * γ₀ < γ →
  WalkFamilies.Admissible hD RW 𝔔 (fineSet S Ysh) Φ ∧
  ∀ z : ℂ, 2 * (S.L : ℝ) ^ 2 * B2' * Mstar * t + (S.L : ℝ) ^ 2 * (1 + ‖z‖) * n' < cGam' →
    16 * (S.L : ℝ) ^ 3 * (1 + ‖z‖) * γ₀ < γ →
    WalkFamilies.Admissible hD RW 𝔔 (fineSet S Ysh) (Quad.mix (S := T) U A' K ψ p'' z)

end ArgumentAdmissible

end WalkFamilies
end CoreLean

end
