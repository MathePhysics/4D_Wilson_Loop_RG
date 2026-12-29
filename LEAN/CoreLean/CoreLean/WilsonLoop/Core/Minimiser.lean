module

public import CoreLean.WilsonLoop.Core.CriticalCovariance
public import CoreLean.WilsonLoop.Core.CriticalExistence
public import CoreLean.WilsonLoop.Core.CriticalMinimality
public import CoreLean.WilsonLoop.Core.CriticalRegular
public import CoreLean.WilsonLoop.Core.CubeCollar
public import CoreLean.WilsonLoop.Core.MinimiserFloors

/-!
# The minimal orbit — `thm:minimiser` and `thm:support` of the Core

`thm:minimiser` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, and its proof)
chooses numbers `M₁`, `R₂`, `a^v_0`, `a^v_1`, `B₃`, depending on `L` and `G` only, such that for
every sequence of domains with the block size `M₁` and a separation `R ≥ R₂`, and all data `V`
regular with a constant `ε₁ ≤ a^v_1`:

* (i) there is `U ∈ 𝔘(B₃ ε₁) ∩ 𝔙(V)` minimal in `𝔘(a^v_0) ∩ 𝔙(V)`;
* (ii) the critical configurations in `𝔘(a^v_0) ∩ 𝔙(V)` form exactly the orbit of `U` under
  `𝒢_𝐁`.

`thm:support` says that the theorem holds with the same numbers on every support `W`
(`def:support`), with `𝔘_W`, `𝔙_W`, `A_W` and the gauge transformations of the sites of `W`.  This
file states the two theorems together, at the generality of the support, as
`CoreLean.WilsonLoop.exists_isCriticalOrbit`, the root of the minimiser branch of the proof, and
with the extension (i′) (the minimal fields form one orbit) as
`CoreLean.WilsonLoop.exists_isMinimalOrbit`.  Both are proved here from the nodes of the Core's
proof, which are stated in `Core/CriticalExistence.lean`, `Core/CriticalRegular.lean`,
`Core/CriticalMinimality.lean` and `Core/CriticalCovariance.lean`, all proved from upstream's
theorems on a support (`Core/SupportedTheorems.lean`, `Core/SupportBridge.lean`,
`Core/DeterminingSetBridge.lean`).  The file derives from
these what the rest of the library uses: the hypothesis `CoreLean.WilsonLoop.MinimalOrbit` of
`Core/MinimalOrbit.lean` at the Core's numbers, the part of (i′) which the Core proves, the
statements with upstream's supported critical fields, and the problem of a cube.

## Main definitions

* `CoreLean.WilsonLoop.MinimiserConstants`: the numbers of `thm:minimiser` with the relations
  among them which the statement asserts; `CoreLean.WilsonLoop.MinimiserConstants.M₁` is
  `M₁ = L^{eM₁}`.
* `CoreLean.WilsonLoop.MinimiserConstants.Fits`: a sequence of domains fits the numbers (`S.L = L`,
  block size `≥ M₁`, `RM ≥ R₂ M₁`, `20 M₁ a_k < ℓ_𝕋`).
* `CoreLean.WilsonLoop.MinimiserThresholds`: floors `e₀`, `R₀` of `eM₁`, `R₂` and a positive ceiling
  `ā₀(eM₁, R₂)` of `a^v_0`; `CoreLean.WilsonLoop.MinimiserThresholds.Holds`: numbers of
  `thm:minimiser` are beyond them.
* `CoreLean.WilsonLoop.MinimiserConstants.HoldsOnSupports`: a property holds on every support of
  every sequence which fits the numbers.
* `CoreLean.WilsonLoop.MinimiserConstants.IsCriticalOrbit`: the conclusion (i), (ii) of
  `thm:minimiser` with `thm:support` at these numbers, for every sequence and every support.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit`: the same with (i′).

## Main statements

* `CoreLean.WilsonLoop.minimalOrbit_of_criticalIsStrictMin`: (i), (ii), (i′) on a set `W` from
  the nodes of the proof.
* `CoreLean.WilsonLoop.exists_isMinimalOrbit`: `thm:minimiser`(i), (ii) and `thm:support`, with
  (i′), from the nodes of the proof, for given floors of `M₁`, `R₂` and ceiling of `a^v_0`.
* `CoreLean.WilsonLoop.exists_isCriticalOrbit`: `thm:minimiser`(i), (ii) and `thm:support`, from
  `exists_isMinimalOrbit`
  (`CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.isCriticalOrbit`).
* `CoreLean.WilsonLoop.MinimiserConstants.HoldsOnSupports.mono` (and `IsCriticalOrbit.mono`,
  `IsMinimalOrbit.mono`): monotonicity in the numbers.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.minimalOrbit`: `MinimalOrbit` holds at
  the numbers of the theorem, on every support.
* `CoreLean.WilsonLoop.MinimiserConstants.IsCriticalOrbit.criticalOrbit_univ`: the case of the
  torus, `thm:minimiser` as stated before `thm:support`.
* `CoreLean.WilsonLoop.MinimiserConstants.isCritical_of_isMinimal`,
  `CoreLean.WilsonLoop.MinimiserConstants.IsCriticalOrbit.mem_orbit_of_isMinimal`: the
  remark after `thm:minimiser`: a minimal field in `𝔘_W(B₃ ε₁)` is critical, and these fields form
  one orbit of `𝒢_𝐁` (proved from `exists_isCriticalOrbit`, no (i′) needed).
* `CoreLean.WilsonLoop.MinimiserConstants.IsCriticalOrbit.supported_iff_mem_orbit`: (ii)
  with upstream's supported critical configurations (`IsSupportedCritical`).
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.cubeTest_eq_of_isMinimal`,
  `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_cubeTest_eq`: the plaquette test
  of a cube is the Core's `f_□` (`eq:plaquette-test`) at the numbers of the theorem.

## Implementation notes

* **The quantifiers.**  The numbers are a `MinimiserConstants G r L`, chosen for `G` (with its
  logarithm radius `r_G` and Lie input) and `L` only; the conclusion then holds for every
  `S : Scales` with `S.L = L` (every `k` and `m_𝕋`), every sequence of domains and every support.
  Following the first remark after `thm:minimiser`, the sequences are those with a block size
  `M = L^e ≥ M₁` and `RM ≥ R₂ M₁` (a sequence with the block size `M` is one with the block size
  `M₁` and the separation `RM/M₁`); `M = M₁`, `R ≥ R₂` is the statement of the theorem.
* **The size of the torus.**  The remark before `thm:walks` supposes `20 M a_k < ℓ_𝕋`
  in the walk expansions and every statement which uses them; `thm:minimiser` uses
  `thm:propagators` at the block size `M₁`, so `MinimiserConstants.Fits` asks
  `10 L^{eM₁} < L^{m_𝕋}` (the same in units of `a₀`).  For the cube it follows from
  `R₂ M₁ ≤ M_c ≤ L^{m_𝕋}`.
* **`M₁`.**  The Core takes `M₁` from `thm:propagators` (`M₁ ≥ 10`), increased to a power of `L`;
  `thm:propagators` is not formalised, so `M₁ = L^{eM₁}` is one of the chosen numbers, with
  `M₁ ≥ 10` and `M₁ ≥ L²` (`def:support`).  Likewise `R₂ ≥ R₁ ≥ 21 L`.
* **The floors.**  The fields `minimiserFloors_fst_le` and `minimiserFloors_snd_le` ask that `eM₁`
  and `R₂` be at least `minimiserFloors G r L` (`Core/MinimiserFloors.lean`), at present the
  numbers of `prop:comparison`, which therefore holds at the numbers of the theorem
  (`MinimiserConstants.hasRestrictionComparison`, with the proof of the proposition in
  `Core/MinimiserComparison.lean`).  They are an addition to the Core: its theorem
  asks of `M₁` only that it be that of `thm:propagators`, and of `R₂` that `R₂ ≥ R₁` and
  `R₂ M₁ ≥ ϱ_b`, and it asserts `prop:comparison` at the same `M₁`, `R₂`.
* **The relations among the numbers.**  `MinimiserConstants` records those of the statement which
  are expressible here: `a^v_0, a^v_1 > 0`, `B₃ ≥ 1`, `2 B₃ a^v_1 ≤ a^v_0`.  The Core's
  `a^v_0 ≤ L⁻² c'₄` and `B₃ a^v_1 ≤ c_b` appear as `a^v_0 ≤ c₂` (`regAvgSmallConst`, implied by
  `L⁻² c'₄ ≤ c₂`) and `B₃ a^v_1 ≤ criticalMarginConst G L`, the threshold of `lem:critical` and of
  the closedness of the critical fields (`Core/CriticalFields.lean`); since the conclusion only
  weakens when `a^v_1` decreases, the second is a consequence of the Core's statement for a smaller
  `a^v_1`.  The relations with the numbers of unformalised results (`ϱ_b`, `c'₅`, `c₅`, `a₅`,
  `C_pf`, `C_J`, `B₅`, `C'₃`, `eq:minimiser-constants`) are not fields of `MinimiserConstants`
  (ledger #93); they are imposed through the statement.  The lower bounds on `M₁`, `R₂`
  (`R₂ ≥ R₁`, `R₂ M₁ ≥ ϱ_b`), as far as they are not in `minimiserFloors`, and
  the two upper bounds on `a^v_0`, `(20L + 3R₁) M₁ L³ a^v_0 ≤ c'₅` and
  `2(M₁ + 1) C_pf a^v_0 ≤ min{c₅, a₅}`, are the floors `e₀`, `R₀` and the ceiling
  `ā₀(eM₁, R₂)` which `exists_isMinimalOrbit` takes as an argument (`MinimiserThresholds`; the
  ceiling may depend on `M₁`).  The upper bounds on `a^v_1` (`eq:minimiser-constants` at fixed
  `a^v_0`) are restored by `HoldsOnSupports.mono`, which also allows a larger `B₃`.
* **(iii), (iv)** of `thm:minimiser` (regularity of the minimiser on cubes, in an axial gauge) are
  not stated here: they need the norms of `1`-forms on cubes of the covering space.
* **(i′).**  The Core states (ii) for the critical fields.  Its remark after the theorem derives
  from (ii) and `lem:critical`(ii) that the minimal fields *in `𝔘(B₃ ε₁)`* form the orbit
  (`IsCriticalOrbit.mem_orbit_of_isMinimal` here).  That *all* minimal fields in
  `𝔘(a^v_0) ∩ 𝔙(V)` do, which the definition of the minimiser of a cube (`def:cube-minimiser`(ii),
  "the minimal configuration ... in the axial gauge") and our `cubeTest` use, is not stated in the
  Core; it follows from the strictness of the minimum in the proof of (i) ("Minimality",
  `lem:slice-convexity`, `lem:admissible-explicit`(iii)).  The proof here runs the minimality
  argument at the critical field itself (`CriticalIsStrictMin`, `Core/CriticalMinimality.lean`),
  which gives (ii) and (i′) together, so that `exists_isCriticalOrbit` is derived from
  `exists_isMinimalOrbit`.
* **Gauge transformations.**  The Core's `𝒢_𝐁` on a support consists of the gauge
  transformations of the sites of `W` trivial on `𝐁`; ours (`DomainSeq.detGauges`) are those of
  all fine sites trivial on `𝐁`.  `SupportField.gauge` reads a transformation on the sites of `W`
  only, and every transformation of the sites of `W` extends by `1`, so the orbits are the same.
* **Upstream's pieces.**  Upstream (`CoreLean.RetainedVariational`, `CoreLean.WalkLocal`) proves
  much of the chain below `thm:minimiser`; the docstring of `exists_isCriticalOrbit` lists the
  files and lemmas, and the docstrings of the nodes say where they enter.

## References

* Core, `thm:minimiser` and the remark after it, `thm:support`, `def:support`, `lem:critical`,
  `def:minimal-sequence` and the remark after it, `def:cube-minimiser`(ii), `eq:layer-condition`.
-/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open RetainedVariational

/-! ### The numbers of the theorem -/

variable (G : GaugeGroup N) [CompactSpace G.carrier] [NeZero N] (r : ℝ) (L : ℕ)

/-- **The numbers of `thm:minimiser`** (Core): `M₁ = L^{eM₁}` (`MinimiserConstants.M₁`),
`R₂`, `a^v_0`, `a^v_1` and `B₃`, with the relations among them which the statement asserts and
which can be expressed here (see the implementation notes of the file: `a^v_0 ≤ c₂` and
`B₃ a^v_1 ≤ criticalMarginConst G L` stand for the Core's `a^v_0 ≤ L⁻² c'₄` and
`B₃ a^v_1 ≤ c_b`). -/
structure MinimiserConstants where
  /-- The exponent of `M₁ = L^{eM₁}`, the block size of the sequences of domains. -/
  eM₁ : ℕ
  /-- The least separation `R₂` of the sequences of domains. -/
  R₂ : ℕ
  /-- The bound `a^v_0` of the set `𝔘(a^v_0)` in which the minimum is taken. -/
  a₀v : ℝ
  /-- The bound `a^v_1` of the regularity of the data. -/
  a₁v : ℝ
  /-- The constant `B₃` of the regularity `U ∈ 𝔘(B₃ ε₁)` of the minimiser. -/
  B₃ : ℝ
  /-- `M₁ = L^{eM₁} ≥ 10` (`thm:propagators`); see `MinimiserConstants.ten_le_M₁`. -/
  ten_le_pow_eM₁ : 10 ≤ L ^ eM₁
  /-- `M₁ ≥ L²` (`def:support`). -/
  two_le_eM₁ : 2 ≤ eM₁
  /-- `R₂ ≥ R₁ ≥ 21 L` (`thm:propagators`). -/
  twentyOne_mul_le_R₂ : 21 * L ≤ R₂
  /-- `eM₁` is above the floor of the results which use the theorem (`minimiserFloors`; not in the
  Core). -/
  minimiserFloors_fst_le : (minimiserFloors G r L).1 ≤ eM₁
  /-- `R₂` is above the floor of the results which use the theorem (`minimiserFloors`; not in the
  Core). -/
  minimiserFloors_snd_le : (minimiserFloors G r L).2 ≤ R₂
  a₀v_pos : 0 < a₀v
  a₁v_pos : 0 < a₁v
  one_le_B₃ : 1 ≤ B₃
  two_mul_B₃_mul_a₁v_le : 2 * B₃ * a₁v ≤ a₀v
  /-- `a^v_0 ≤ c₂`, implied by the Core's `a^v_0 ≤ L⁻² c'₄`. -/
  a₀v_le_regAvgSmallConst : a₀v ≤ regAvgSmallConst G r L
  /-- `B₃ a^v_1 ≤ criticalMarginConst G L`, in the role of the Core's `B₃ a^v_1 ≤ c_b`. -/
  B₃_mul_a₁v_le_criticalMarginConst : B₃ * a₁v ≤ criticalMarginConst G L

namespace MinimiserConstants

variable {G r L} (K : MinimiserConstants G r L)

/-- The block size `M₁ = L^{eM₁}` of `thm:minimiser`. -/
def M₁ : ℕ := L ^ K.eM₁

@[simp]
theorem M₁_def : K.M₁ = L ^ K.eM₁ := rfl

/-- `M₁ ≥ 10` (`thm:propagators`). -/
theorem ten_le_M₁ : 10 ≤ K.M₁ := K.ten_le_pow_eM₁

/-- `L > 1`, since `L^{eM₁} ≥ 10`. -/
theorem one_lt_L (K : MinimiserConstants G r L) : 1 < L := by
  by_contra! h
  have := pow_le_one₀ (n := K.eM₁) (Nat.zero_le L) h
  have := K.ten_le_pow_eM₁
  omega

/-- `L > 0`. -/
theorem L_pos (K : MinimiserConstants G r L) : 0 < L := zero_lt_one.trans K.one_lt_L

theorem M₁_pos : 0 < K.M₁ := pow_pos K.L_pos _

/-- `R₂ > 0`. -/
theorem R₂_pos : 0 < K.R₂ := by
  have := K.twentyOne_mul_le_R₂
  have := K.one_lt_L
  omega

/-- `B₃ > 0`, since `B₃ ≥ 1`. -/
theorem B₃_pos : 0 < K.B₃ := zero_lt_one.trans_le K.one_le_B₃

/-- `B₃ ≥ 0`, since `B₃ ≥ 1`. -/
theorem B₃_nonneg : 0 ≤ K.B₃ := K.B₃_pos.le

/-- **The numbers of the plaquette tests at the numbers `K` of `thm:minimiser`** (Core,
`def:cube-minimiser`, `sec:free-data`): the log radius `r`, the Lie input, the exponent `eMc` of the
block size `M_c` of the minimal sequences, and the numbers `M₁`, `a^v_0`, `a^v_1` of `K`. -/
@[simps]
def cubeTestParams (hr : G.IsLogRadius r) (hG : G.LieInput) (C : CubeSystem) (eMc : ℕ)
    (heMc : eMc ≤ C.mT) : CubeTestParams C G where
  r := r
  hr := hr
  hG := hG
  eMc := eMc
  heMc := heMc
  M₁ := K.M₁
  a₀v := K.a₀v
  a₁v := K.a₁v

/-- **Plaquette tests are those of `K` and `M_c = L^{eMc}`** iff their radius `r_G`, the exponent
of their block size and their numbers `M₁`, `a^v_0`, `a^v_1` are those of `K` and `eMc`: the other
fields are proofs. -/
theorem eq_cubeTestParams_iff {hr : G.IsLogRadius r} {hG : G.LieInput} {C : CubeSystem}
    {eMc : ℕ} {heMc : eMc ≤ C.mT} {P : CubeTestParams C G} :
    P = K.cubeTestParams hr hG C eMc heMc ↔
      P.r = r ∧ P.eMc = eMc ∧ P.M₁ = K.M₁ ∧ P.a₀v = K.a₀v ∧ P.a₁v = K.a₁v := by
  constructor
  · rintro rfl
    simp
  · obtain ⟨r', hr', hG', e', he', M, a, b⟩ := P
    rintro ⟨rfl, rfl, h₁, h₀, h₁'⟩
    simp_all [cubeTestParams]

/-- `R₂ M₁ ≥ 2`, the condition under which a support has upstream's collar. -/
theorem two_le_R₂_mul_M₁ : 2 ≤ K.R₂ * K.M₁ := by
  have := K.twentyOne_mul_le_R₂
  have := K.one_lt_L
  have := K.ten_le_M₁
  nlinarith

/-- `eM₁ ≤ b` when `R₂ M₁ ≤ L^b`: a block size `L^b ≥ R₂ M₁` is at least `M₁`. -/
theorem eM₁_le_of_mul_le {b : ℕ} (h : K.R₂ * K.M₁ ≤ L ^ b) : K.eM₁ ≤ b :=
  le_of_mul_pow_le_pow K.one_lt_L K.R₂_pos h

/-- `10 M₁ < L^m` when `R₂ M₁ ≤ L^b` and `b ≤ m`. -/
theorem ten_mul_lt_of_mul_le {b m : ℕ} (h : K.R₂ * K.M₁ ≤ L ^ b) (hb : b ≤ m) :
    10 * K.M₁ < L ^ m := by
  have h21 := K.twentyOne_mul_le_R₂
  have hL := K.one_lt_L
  have h10 : 10 * K.M₁ < K.R₂ * K.M₁ := Nat.mul_lt_mul_of_pos_right (by omega) K.M₁_pos
  have hle : L ^ b ≤ L ^ m := Nat.pow_le_pow_right (by omega) hb
  omega

/-- `2L ≤ 27 L^b` when `R₂ M₁ ≤ L^b` (then `b ≥ eM₁ ≥ 2`). -/
theorem two_mul_L_le_of_mul_le {b : ℕ} (h : K.R₂ * K.M₁ ≤ L ^ b) : 2 * L ≤ 27 * L ^ b := by
  have hb : 1 ≤ b := le_trans (by have := K.two_le_eM₁; omega) (K.eM₁_le_of_mul_le h)
  have : L ≤ L ^ b := Nat.le_self_pow (by omega) L
  omega

/-- **A sequence of domains fits the numbers `K`** (Core, `thm:minimiser` and the first remark
after it): it fits the block size `M₁ = L^{eM₁}` and the separation `R₂` of `K`
(`DomainSeq.FitsBlock`: `S.L = L`, a block size `L^e ≥ M₁`, `R L^e ≥ R₂ M₁`, and
`20 M₁ a_k < ℓ_𝕋`, that is `10 M₁ < L^{m_𝕋}` in units of `a₀`, the remark before `thm:walks`).

A sequence with the block size `M = L^e ≥ M₁` and `RM ≥ R₂ M₁` is one with the block size `M₁` and
the separation `RM/M₁ ≥ R₂`; `M = M₁`, `R ≥ R₂` is the statement of the theorem.  The condition
`20 M₁ a_k < ℓ_𝕋` is the standing assumption of the remark before `thm:walks` for the walk
expansions "and every statement which uses them": the proof of `thm:minimiser` uses
`thm:propagators` at the block size `M₁` through `lem:plaquette-fields`. -/
abbrev Fits {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) : Prop :=
  D.FitsBlock L K.eM₁ K.R₂

variable {K} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}

/-- A sequence which fits numbers with a larger `M₁` and `R₂` fits `K`. -/
theorem Fits.of_le {K' : MinimiserConstants G r L} (h : K'.Fits D) (he : K.eM₁ ≤ K'.eM₁)
    (hR : K.R₂ ≤ K'.R₂) : K.Fits D :=
  DomainSeq.FitsBlock.mono h he hR

/-- `R₂ M₁ ≥ 2` in the units of the sequence. -/
theorem Fits.two_le_R₂_mul (h : K.Fits D) : 2 ≤ K.R₂ * S.L ^ K.eM₁ :=
  h.L_eq ▸ K.two_le_R₂_mul_M₁

/-- `RM ≥ 4L` for the sequences of the theorem (the remark after `thm:minimiser`: `RM₁ ≥ 4L`
because `R ≥ R₂ ≥ R₁`). -/
theorem Fits.four_mul_L_le (h : K.Fits D) : 4 * S.L ≤ R * S.L ^ e :=
  DomainSeq.FitsBlock.four_mul_L_le h (by have := K.twentyOne_mul_le_R₂; omega)

/-- `RM ≥ 2L` for the sequences of the theorem (`Fits.four_mul_L_le`). -/
theorem Fits.two_mul_L_le (h : K.Fits D) : 2 * S.L ≤ R * S.L ^ e :=
  le_trans (by omega) h.four_mul_L_le

/-- `a^v_0 ≤ c₂` in the units of the sequence. -/
theorem Fits.a₀v_le_regAvgSmallConst (h : K.Fits D) : K.a₀v ≤ regAvgSmallConst G r S.L :=
  h.L_eq ▸ K.a₀v_le_regAvgSmallConst

variable (K)

/-- **A property holds on every support at the numbers `K`**: `P D W a^v_0 a^v_1 B₃` holds for
every sequence of domains `D` which fits `K` (`MinimiserConstants.Fits`) and every support `W` of
it for `M₁` and `R₂` (`def:support`), at the numbers `a^v_0`, `a^v_1`, `B₃` of `K`.  This is the
shape of the conclusion of `thm:minimiser` with `thm:support`; it is `HoldsOnSupportsAt` at the
numbers `M₁`, `R₂` of `K`. -/
def HoldsOnSupports
    (P : ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R], DomainSeq S e he R →
      Finset (Site S.size) → ℝ → ℝ → ℝ → Prop) : Prop :=
  HoldsOnSupportsAt L K.eM₁ K.R₂ fun D W ↦ P D W K.a₀v K.a₁v K.B₃

variable {K}

/-- **Monotonicity in the numbers**: a property which only weakens when `a^v_1` decreases and `B₃`
increases and holds on every support at the numbers `K` holds at numbers `K'` with a larger `M₁`,
`R₂` and `B₃`, a smaller `a^v_1`, and the same `a^v_0` (the sequences, supports and data for `K'`
are among those for `K`). -/
theorem HoldsOnSupports.mono
    {P : ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R], DomainSeq S e he R →
      Finset (Site S.size) → ℝ → ℝ → ℝ → Prop}
    (hP : ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)
      (W : Finset (Site S.size)) (a₀ a₁ a₁' B B' : ℝ), a₁' ≤ a₁ → B ≤ B' → P D W a₀ a₁ B →
        P D W a₀ a₁' B')
    {K' : MinimiserConstants G r L} (h : K.HoldsOnSupports P) (he : K.eM₁ ≤ K'.eM₁)
    (hR : K.R₂ ≤ K'.R₂) (ha₀ : K'.a₀v = K.a₀v) (ha₁ : K'.a₁v ≤ K.a₁v) (hB : K.B₃ ≤ K'.B₃) :
    K'.HoldsOnSupports P := by
  rw [HoldsOnSupports, ha₀]
  exact HoldsOnSupportsAt.mono h (fun D W ↦ hP D W _ _ _ _ _ ha₁ hB) he hR

variable (K) (hr : G.IsLogRadius r) (hG : G.LieInput)

/-- **`thm:minimiser`(i), (ii) with `thm:support` at the numbers `K`**: `CriticalOrbit` holds on
every support of every sequence of domains which fits `K` (`MinimiserConstants.Fits`: `S.L = L`,
a block size `L^e ≥ M₁` with `R L^e ≥ R₂ M₁`, and `20 M₁ a_k < ℓ_𝕋`). -/
def IsCriticalOrbit : Prop :=
  K.HoldsOnSupports fun D W ↦ CriticalOrbit hr D W hG

/-- **`thm:minimiser`(i), (ii), (i′) with `thm:support` at the numbers `K`**: `MinimalOrbit`
holds on every support of every sequence of domains which fits `K`. -/
def IsMinimalOrbit : Prop :=
  K.HoldsOnSupports fun D W ↦ MinimalOrbit hr D W hG

variable {K hr hG}

/-- `IsMinimalOrbit` contains `IsCriticalOrbit`; so `exists_isMinimalOrbit` implies
`exists_isCriticalOrbit`. -/
theorem IsMinimalOrbit.isCriticalOrbit (h : K.IsMinimalOrbit hr hG) : K.IsCriticalOrbit hr hG :=
  fun _ _ _ _ _ D hK heM₁ W ↦ (h D hK heM₁ W).criticalOrbit

/-- **Monotonicity in the numbers** for `IsCriticalOrbit` (`HoldsOnSupports.mono`): a larger
`M₁`, `R₂` and `B₃` and a smaller `a^v_1`.  The relations among the numbers which
`MinimiserConstants` omits (with the numbers of unformalised results) that are upper bounds on
`a^v_1` can be restored this way; the lower bounds on `M₁`, `R₂` and the upper bounds on `a^v_0`
are arguments of `exists_isMinimalOrbit` (ledger #93). -/
theorem IsCriticalOrbit.mono {K' : MinimiserConstants G r L} (h : K.IsCriticalOrbit hr hG)
    (he : K.eM₁ ≤ K'.eM₁) (hR : K.R₂ ≤ K'.R₂) (ha₀ : K'.a₀v = K.a₀v) (ha₁ : K'.a₁v ≤ K.a₁v)
    (hB : K.B₃ ≤ K'.B₃) : K'.IsCriticalOrbit hr hG :=
  HoldsOnSupports.mono (P := fun D W ↦ CriticalOrbit hr D W hG)
    (fun _ _ _ _ _ _ _ h hB H ↦ CriticalOrbit.mono H h hB) h he hR ha₀ ha₁ hB

/-- **Monotonicity in the numbers** for `IsMinimalOrbit` (`HoldsOnSupports.mono`). -/
theorem IsMinimalOrbit.mono {K' : MinimiserConstants G r L} (h : K.IsMinimalOrbit hr hG)
    (he : K.eM₁ ≤ K'.eM₁) (hR : K.R₂ ≤ K'.R₂) (ha₀ : K'.a₀v = K.a₀v) (ha₁ : K'.a₁v ≤ K.a₁v)
    (hB : K.B₃ ≤ K'.B₃) : K'.IsMinimalOrbit hr hG :=
  HoldsOnSupports.mono (P := fun D W ↦ MinimalOrbit hr D W hG)
    (fun _ _ _ _ _ _ _ h hB H ↦ MinimalOrbit.mono H h hB) h he hR ha₀ ha₁ hB

end MinimiserConstants

/-! ### Thresholds on the numbers -/

section Thresholds

variable {G L}

/-- **Thresholds on the numbers `eM₁`, `R₂`, `a^v_0` of `thm:minimiser`** (Core, the proof of
`thm:minimiser`, "Constants"): floors of `eM₁` and `R₂` and a positive ceiling of `a^v_0` which
depends on them, the argument of `exists_isMinimalOrbit`. -/
structure MinimiserThresholds where
  /-- The floor of the exponent of `M₁ = L^{eM₁}`. -/
  e₀ : ℕ
  /-- The floor of `R₂`. -/
  R₀ : ℕ
  /-- The ceiling of `a^v_0`, a function of `eM₁` and `R₂`. -/
  ā₀ : ℕ → ℕ → ℝ
  /-- The ceiling is positive: there are numbers `a^v_0 > 0` below it. -/
  ā₀_pos : ∀ e R, 0 < ā₀ e R

namespace MinimiserThresholds

/-- **The numbers `K` of `thm:minimiser` are beyond the thresholds**: `e₀ ≤ eM₁`, `R₀ ≤ R₂` and
`a^v_0 ≤ ā₀(eM₁, R₂)`. -/
structure Holds (T : MinimiserThresholds) {r : ℝ} (K : MinimiserConstants G r L) : Prop where
  e₀_le : T.e₀ ≤ K.eM₁
  R₀_le : T.R₀ ≤ K.R₂
  a₀v_le : K.a₀v ≤ T.ā₀ K.eM₁ K.R₂

/-- The thresholds `0`, `0`, `1`. -/
instance : Inhabited MinimiserThresholds :=
  ⟨{ e₀ := 0, R₀ := 0, ā₀ := 1, ā₀_pos := fun _ _ ↦ one_pos }⟩

/-- The larger floors and the smaller ceiling. -/
instance : Max MinimiserThresholds :=
  ⟨fun T T' ↦
    { e₀ := max T.e₀ T'.e₀
      R₀ := max T.R₀ T'.R₀
      ā₀ := T.ā₀ ⊓ T'.ā₀
      ā₀_pos := fun e R ↦ lt_min (T.ā₀_pos e R) (T'.ā₀_pos e R) }⟩

/-- Numbers are beyond `T ⊔ T'` iff they are beyond both. -/
@[simp] theorem holds_sup {T T' : MinimiserThresholds} {r : ℝ} {K : MinimiserConstants G r L} :
    (T ⊔ T').Holds K ↔ T.Holds K ∧ T'.Holds K :=
  ⟨fun h ↦ ⟨⟨(le_max_left _ _).trans h.e₀_le, (le_max_left _ _).trans h.R₀_le,
      h.a₀v_le.trans (min_le_left _ _)⟩, ⟨(le_max_right _ _).trans h.e₀_le,
      (le_max_right _ _).trans h.R₀_le, h.a₀v_le.trans (min_le_right _ _)⟩⟩,
    fun ⟨h, h'⟩ ↦ ⟨max_le h.e₀_le h'.e₀_le, max_le h.R₀_le h'.R₀_le,
      le_min h.a₀v_le h'.a₀v_le⟩⟩

end MinimiserThresholds

end Thresholds

/-! ### The proof from the nodes on a support -/

section Nodes

variable {G r} {hr : G.IsLogRadius r} {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)}

omit [NeZero N] in
/-- **`thm:minimiser`(i), (ii) and (i′) on `W` from the nodes of its proof** (Core, the proof of
`thm:minimiser`, rearranged as in `Core/CriticalMinimality.lean`): on a set `W`, if
* data regular with a constant `0 ≤ ε₁ ≤ a^v_1` have a field critical in `𝔘_W(B₃ ε₁) ∩ 𝔙_W(V)`
  (`HasCriticalFields`, the induction of the proof),
* `lem:critical-regular` holds with numbers `c_lc`, `B_lc` (`CriticalRegularBound`),
* a field critical in `𝔘_W(c) ∩ 𝔙_W(V)` is the strict minimum up to `𝒢_𝐁` on
  `𝔘_W(a^v_0) ∩ 𝔙_W(V)` (`CriticalIsStrictMin`, with `lem:slice-convexity`), and
* the critical fields in `𝔘_W(a^v_0) ∩ 𝔙_W(V)` form a union of orbits of `𝒢_𝐁`
  (`CriticalFieldsOrbitClosed`, `lem:problem-covariance`),
and the numbers satisfy `B₃ a^v_1 ≤ min {c, a^v_0}`, `a^v_0 ≤ c_lc` and
`B_lc a^v_1 ≤ min {c_lc, c}`, then `MinimalOrbit` holds on `W` at `a^v_0`, `a^v_1`, `B₃`.

(i) is the critical field of the induction, minimal by the strictness node; (ii): a critical field
of `𝔘_W(a^v_0) ∩ 𝔙_W(V)` lies in `𝔘_W(c)` by `lem:critical-regular`, so that both fields have the
least action, and the strictness puts it in the orbit; (i′): a minimal field has the least action
too. -/
theorem minimalOrbit_of_criticalIsStrictMin {a₀ a₁ B₃ c cₗ Bₗ : ℝ}
    (hE : HasCriticalFields hr D W hG a₁ B₃) (hCR : CriticalRegularBound hr D W hG cₗ Bₗ)
    (hM : CriticalIsStrictMin hr D W hG a₀ c) (hcov : CriticalFieldsOrbitClosed hr D W hG a₀)
    (hB₃ : 0 ≤ B₃) (hc : 0 < c) (hBₗ : 0 ≤ Bₗ) (hB₃c : B₃ * a₁ ≤ c) (hB₃a₀ : B₃ * a₁ ≤ a₀)
    (ha₀cₗ : a₀ ≤ cₗ) (hBₗcₗ : Bₗ * a₁ ≤ cₗ) (hBₗc : Bₗ * a₁ ≤ c) :
    MinimalOrbit hr D W hG a₀ a₁ B₃ := by
  -- the critical field of the induction, in `𝔘_W(c)` and in `𝔘_W(a₀)`
  have hcrit : ∀ (V : Data G S) (ε₁ : ℝ), 0 ≤ ε₁ → ε₁ ≤ a₁ → IsRegularData hr D W V ε₁ →
      ∃ U, IsCritical hr D W hG c V U ∧ U ∈ regularFields D W hG (B₃ * ε₁) ∧
        U ∈ regularFields D W hG a₀ := by
    intro V ε₁ hε₁₀ hε₁ hV
    obtain ⟨U, hU⟩ := hE V ε₁ hε₁₀ hε₁ hV
    have hBε : B₃ * ε₁ ≤ B₃ * a₁ := mul_le_mul_of_nonneg_left hε₁ hB₃
    exact ⟨U, hU.mono (hBε.trans hB₃c), hU.1.1, regularFields_mono (hBε.trans hB₃a₀) hU.1.1⟩
  -- a field critical in `𝔘_W(a₀)` lies in `𝔘_W(c)` (`lem:critical-regular`)
  have hreg : ∀ (V : Data G S) (ε₁ : ℝ) (U : SupportField G W), 0 ≤ ε₁ → ε₁ ≤ a₁ →
      IsRegularData hr D W V ε₁ → IsCritical hr D W hG a₀ V U → IsCritical hr D W hG c V U := by
    intro V ε₁ U hε₁₀ hε₁ hV hU
    have hBε : Bₗ * ε₁ ≤ Bₗ * a₁ := mul_le_mul_of_nonneg_left hε₁ hBₗ
    exact hU.of_mem_regularFields (hCR.mem_regularFields hε₁₀ hV ha₀cₗ (hBε.trans hBₗcₗ) hU hc
      (hBε.trans hBₗc))
  refine ⟨fun V ε₁ hε₁₀ hε₁ hV ↦ ?_, fun V ε₁ hε₁₀ hε₁ hV U₁ U₂ h₁ h₂ ↦ ?_⟩
  · obtain ⟨U, hUc, hUB, hUa⟩ := hcrit V ε₁ hε₁₀ hε₁ hV
    refine ⟨U, hUB, hM.isMinimal hUc hUa, Set.ext fun U' ↦ ⟨fun hU' ↦ ?_, fun hU' ↦
      hcov V U U' (hUc.of_mem_regularFields hUa) hU'⟩⟩
    exact hM.mem_orbit_of_isCritical hUc hUa (hreg V ε₁ U' hε₁₀ hε₁ hV hU') hU'.1.1
  · obtain ⟨U, hUc, -, hUa⟩ := hcrit V ε₁ hε₁₀ hε₁ hV
    rw [MulAction.orbit_eq_iff.2 (hM.mem_orbit_of_isMinimal hUc hUa h₁)]
    exact hM.mem_orbit_of_isMinimal hUc hUa h₂

end Nodes

/-! ### The theorems of the Core -/

variable {G r}

/-- **The minimal orbit with the orbit of the minimisers** (Core, `thm:minimiser`(i), (ii) and
its proof, with `thm:support`, and the statement (i′): the minimal fields in
`𝔘_W(a^v_0) ∩ 𝔙_W(V)` form one orbit of `𝒢_𝐁`).  For a compact connected gauge group (the
standing assumption of the Core) with a logarithm radius `r_G` and a Lie input, for `L ≥ 3`, for
floors `e₀`, `R₀` and a positive ceiling `ā₀(eM₁, R₂)`, there are numbers `M₁ = L^{eM₁}`, `R₂`,
`a^v_0`, `a^v_1`, `B₃` (`MinimiserConstants`) with `eM₁ ≥ e₀`, `R₂ ≥ R₀` and
`a^v_0 ≤ ā₀(eM₁, R₂)` such that for every sequence of domains which fits them
(`MinimiserConstants.Fits`), every support `W`, and all data regular on `W` with a constant
`0 ≤ ε₁ ≤ a^v_1`: (i) there is `U ∈ 𝔘_W(B₃ ε₁) ∩ 𝔙_W(V)` minimal in `𝔘_W(a^v_0) ∩ 𝔙_W(V)`;
(ii) the critical configurations in `𝔘_W(a^v_0) ∩ 𝔙_W(V)` form exactly the orbit of `U` under
`𝒢_𝐁`; (i′) the minimal fields form one orbit of `𝒢_𝐁`.

The floors and the ceiling carry the relations of the Core among the numbers which involve the
numbers of unformalised results (ledger #93): the lower bounds on `M₁` and `R₂` (`R₂ ≥ R₁`,
`R₂ M₁ ≥ ϱ_b`) and the two upper bounds on `a^v_0`, `(20L + 3R₁) M₁ L³ a^v_0 ≤ c'₅` and
`2(M₁ + 1) C_pf a^v_0 ≤ min {c₅, a₅}`, which depend on `M₁`.  The upper bounds on `a^v_1`
(`eq:minimiser-constants`) are restored afterwards by `IsMinimalOrbit.mono`.  At the
thresholds `default`, with `e₀ = R₀ = 0` and `ā₀ = 1`, the statement has no side condition.

(i′) is not stated in the Core, which uses it in `def:cube-minimiser`(ii); the proof here derives it
from the strictness of the minimum of `lem:slice-convexity` (stated in the Core) and the uniqueness
of `lem:admissible-explicit`(iii), through `CriticalIsStrictMin`, which gives (ii) as well.

**The proof** chooses the numbers from those of four nodes and applies
`minimalOrbit_of_criticalIsStrictMin` on each support:
* `exists_hasCriticalFields` (`Core/CriticalExistence.lean`): the induction of the proof of
  `thm:minimiser`, from upstream's `CoreLean.RetainedVariational.retained_supported_minimal_orbit`
  (`exists_supportedMinimiser`, `Core/SupportedTheorems.lean`, read on our supports through
  `Core/SupportBridge.lean`);
* `exists_criticalRegularBound` (`Core/CriticalRegular.lean`): `lem:critical-regular`, from
  upstream's `CoreLean.RetainedVariational.retained_supported_critical_regular_at_least`
  (`exists_supportedCriticalRegular`, `Core/SupportedTheorems.lean`);
* `exists_criticalIsStrictMin` (`Core/CriticalMinimality.lean`): the minimality, with the
  strictness of `lem:slice-convexity`, from upstream's
  `CoreLean.RetainedVariational.retained_supported_orbit_comparison_provider`
  (`exists_supportedOrbitComparison`);
* `exists_criticalFieldsOrbitClosed` (`Core/CriticalCovariance.lean`): `lem:problem-covariance`
  for the critical fields and `𝒢_𝐁`, for `2L ≤ RM`, below its threshold `δ = δ_rows / L²`
  standing for `L⁻² c'₄`, by the Core's proof (`Q(U^u) Ad_u = Ad_u Q(U)`,
  `J(U^u) = Ad_u J(U)`), and `fieldsWithData_gauge_of_mem_detGauges`.
The numbers: `M₁` and `R₂` are the largest of the nodes', the floors `e₀`, `R₀` and
`minimiserFloors G r L` (with `M₁ ≥ L³ ≥ 10`, `R₂ ≥ 21 L`),
`a^v_0 = min {a₀, c_lc, c₂, δ, ā₀(eM₁, R₂)}`, `B₃ = B` of the induction, and
`a^v_1` is small enough for `B₃ a^v_1 ≤ c`, `2 B₃ a^v_1 ≤ a^v_0`, `B_lc a^v_1 ≤ min {c_lc, c}`,
`B₃ a^v_1 ≤ criticalMarginConst G L`.  The nodes' numbers do not depend on the ceiling, which is
why it may depend on `M₁` and `R₂`.

Departures from the source: (iii) and (iv) of `thm:minimiser` are not stated (ledger #92); when
they are added they must be a further conjunct on the same numbers `K`, not a separate
existential.  The relations with the numbers of unformalised results are the floors and the
ceiling (#93).  `M₁` is one of the chosen numbers rather than the number of `thm:propagators`
(#94).  The Core's `a^v_0 ≤ L⁻² c'₄` and `B₃ a^v_1 ≤ c_b` appear as `a^v_0 ≤ c₂`, implied by
`L⁻² c'₄ ≤ c₂`, and `B₃ a^v_1 ≤ criticalMarginConst G L`, the threshold of `lem:critical` and of the
closedness of the critical fields, a consequence of the Core's statement for a smaller `a^v_1`,
which is chosen last (#65; see the
implementation notes of the file).  The proof uses `lem:problem-covariance` for the critical
fields in the Core's form, for `2L ≤ RM` and below its threshold `δ = δ_rows / L²`, which stands
for the unformalised `L⁻² c'₄` (#162), so that `a^v_0 ≤ δ` is one more upper bound on the chosen
number `a^v_0` (#164).  The condition `20 M₁ a_k < ℓ_𝕋` of the remark before `thm:walks` is part
of `MinimiserConstants.Fits` (#95). -/
theorem exists_isMinimalOrbit (hr : G.IsLogRadius r) (hG : G.LieInput)
    [ConnectedSpace G.carrier] {L : ℕ} (hL : 3 ≤ L) (T : MinimiserThresholds) :
    ∃ K : MinimiserConstants G r L, T.Holds K ∧ K.IsMinimalOrbit hr hG := by
  obtain ⟨e₀, R₀, ā₀, hā₀⟩ := T
  obtain ⟨eE, RE, a₁E, BE, ha₁E, hBE, hE⟩ := exists_hasCriticalFields hr hG hL
  obtain ⟨eC, RC, cC, BC, hcC, hBC, hC⟩ := exists_criticalRegularBound hr hG hL
  obtain ⟨eM, RM, a₀M, cM, ha₀M, hcM, hM⟩ := exists_criticalIsStrictMin hr hG hL
  obtain ⟨δ, hδ, hcov⟩ := exists_criticalFieldsOrbitClosed hr hG hL
  generalize heM₁ : max (max eE eC) (max eM (max 3 (max e₀ (minimiserFloors G r L).1))) = eM₁
  generalize hR₂ : max (max RE RC) (max RM (max (21 * L) (max R₀ (minimiserFloors G r L).2))) = R₂
  have hle := heM₁.le
  have hRle := hR₂.le
  simp only [max_le_iff] at hle hRle
  obtain ⟨⟨heE, heC⟩, heM, h3, he₀, heF⟩ := hle
  obtain ⟨⟨hRE, hRC⟩, hRM, h21, hR₀, hRF⟩ := hRle
  have hc₂ := regAvgSmallConst_pos G hr.pos (by omega : 0 < L)
  have hcm := criticalMarginConst_pos G L
  have hBE₀ : 0 < BE := zero_lt_one.trans_le hBE
  have hBC₀ : 0 < BC := zero_lt_one.trans_le hBC
  generalize ha₀def :
    min (min a₀M cC) (min (min (regAvgSmallConst G r L) δ) (ā₀ eM₁ R₂)) = a₀
  have ha₀ : 0 < a₀ := ha₀def ▸ lt_min (lt_min ha₀M hcC) (lt_min (lt_min hc₂ hδ) (hā₀ _ _))
  have ha₀le := ha₀def.symm.le
  simp only [le_min_iff] at ha₀le
  generalize ha₁def : min (min a₁E (min (cM / BE) (a₀ / (2 * BE))))
    (min (min (cC / BC) (cM / BC)) (criticalMarginConst G L / BE)) = a₁
  have ha₁ : 0 < a₁ := ha₁def ▸ lt_min (lt_min ha₁E (lt_min (div_pos hcM hBE₀)
    (div_pos ha₀ (by positivity)))) (lt_min (lt_min (div_pos hcC hBC₀) (div_pos hcM hBC₀))
    (div_pos hcm hBE₀))
  have ha₁le := ha₁def.symm.le
  simp only [le_min_iff] at ha₁le
  obtain ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, h₅⟩, h₆⟩ := ha₁le
  rw [le_div_iff₀' hBE₀] at h₂ h₆
  rw [le_div_iff₀' (by positivity)] at h₃
  rw [le_div_iff₀' hBC₀] at h₄ h₅
  have hL3 : 10 ≤ L ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hL 3)
  let K : MinimiserConstants G r L :=
    { eM₁ := eM₁
      R₂ := R₂
      a₀v := a₀
      a₁v := a₁
      B₃ := BE
      ten_le_pow_eM₁ := hL3.trans (Nat.pow_le_pow_right (by omega) h3)
      two_le_eM₁ := le_trans (by norm_num) h3
      twentyOne_mul_le_R₂ := h21
      minimiserFloors_fst_le := heF
      minimiserFloors_snd_le := hRF
      a₀v_pos := ha₀
      a₁v_pos := ha₁
      one_le_B₃ := hBE
      two_mul_B₃_mul_a₁v_le := h₃
      a₀v_le_regAvgSmallConst := ha₀le.2.1.1
      B₃_mul_a₁v_le_criticalMarginConst := h₆ }
  refine ⟨K, ⟨he₀, hR₀, ha₀le.2.2⟩, fun S e he R _ D hK heK W ↦ ?_⟩
  have hcol := W.supportCollar (MinimiserConstants.Fits.two_le_R₂_mul hK)
  exact minimalOrbit_of_criticalIsStrictMin
    ((hE D (DomainSeq.FitsBlock.mono hK heE hRE) (heE.trans heK) (W.mono heE hRE)).mono h₁)
    (hC D (DomainSeq.FitsBlock.mono hK heC hRC) (heC.trans heK) (W.mono heC hRC))
    ((hM D (DomainSeq.FitsBlock.mono hK heM hRM) (heM.trans heK) (W.mono heM hRM)).mono
      ha₀le.1.1 le_rfl)
    (hcov D W.sites hK.L_eq ((Nat.mul_le_mul_right _ (by norm_num : 2 ≤ 4)).trans
      (MinimiserConstants.Fits.four_mul_L_le hK)) hcol ha₀.le ha₀le.2.1.2)
    hBE₀.le hcM hBC₀.le h₂ (by nlinarith) ha₀le.1.2 h₄ h₅

/-- **The minimal orbit** (Core, `thm:minimiser`(i), (ii) and its proof, on a support by
`thm:support`).  For a compact connected gauge group (the standing assumption of the
Core) with a logarithm radius `r_G` and a Lie input, for `L ≥ 3`, for floors `e₀`, `R₀` and a
positive ceiling `ā₀(eM₁, R₂)`, there are numbers `M₁ = L^{eM₁}`, `R₂`, `a^v_0`, `a^v_1`, `B₃`
(`MinimiserConstants`) with `eM₁ ≥ e₀`, `R₂ ≥ R₀` and `a^v_0 ≤ ā₀(eM₁, R₂)` such that for every
sequence of domains which fits them (a block size `M ≥ M₁`, `RM ≥ R₂ M₁`, `20 M₁ a_k < ℓ_𝕋`;
`MinimiserConstants.Fits`), every support `W`, and all data regular on `W` with a constant
`0 ≤ ε₁ ≤ a^v_1`: (i) there is `U ∈ 𝔘_W(B₃ ε₁) ∩ 𝔙_W(V)` minimal in `𝔘_W(a^v_0) ∩ 𝔙_W(V)`;
(ii) the critical configurations in `𝔘_W(a^v_0) ∩ 𝔙_W(V)` form exactly the orbit of `U` under
`𝒢_𝐁`.  The floors and the ceiling are as in `exists_isMinimalOrbit` (ledger #93).

It is the part (i), (ii) of `exists_isMinimalOrbit`
(`MinimiserConstants.IsMinimalOrbit.isCriticalOrbit`), whose proof from the nodes of the Core's
proof is described there; (ii) uses the strictness of `lem:slice-convexity`, which the Core
states, as (i′) does.  The nodes are proved from upstream's theorems on a support; the pieces of
upstream's proofs of those theorems (namespaces `CoreLean.RetainedVariational`,
`CoreLean.WalkLocal`, `CoreLean.RetainedGauge`) are:
* `lem:critical` on a support: `retained_critical_supported`
  (`CoreLean/RetainedVariationalSupportedCritical.lean`; here through `IsMinimal.isCritical`);
* `lem:support`: `retained_support_restriction` (`CoreLean/RetainedSupportRestrictionProof.lean`);
* `thm:landau-operators`: `retained_landau_operators`
  (`CoreLean/RetainedLandauOperatorsFinal.lean`);
* `cor:propagators`: `retained_propagator_corollary` (`CoreLean/RetainedPropagatorCorollary.lean`);
* `thm:landau-gauge`: `retained_landau_gauge`, `retained_landau_gauge_torus`
  (`CoreLean/RetainedLandauGaugeTorus.lean`);
* the covariance of the problem: `retained_problem_covariance`
  (`CoreLean/RetainedVariationalAveraging.lean`); the axial representative:
  `retained_axial_representative` (`CoreLean/RetainedAxialRepresentative.lean`);
* the operators of the expansion: `retained_linearising_pair`
  (`CoreLean/RetainedLinearisingPair.lean`),
  `retained_second_operators` (`CoreLean/RetainedSecondOperators.lean`), `retained_cubic_gradient`
  (`CoreLean/RetainedCubicGradient.lean`), `retained_constraint_remainder`
  (`CoreLean/RetainedConstraintRemainder.lean`);
* abstract tools: `CoreLean/SliceConvexity.lean` (strict minimum along slices),
  `CoreLean/FixedPointBall.lean` (`fixed_point_ball`), and `critical_ii_sequence_cone`
  (`CoreLean/LocalLevels.lean`).

Departures from the source: those of `exists_isMinimalOrbit` (ledger #92, #93, #94, #95, #65),
with `IsCriticalOrbit.mono` in place of `IsMinimalOrbit.mono`. -/
theorem exists_isCriticalOrbit (hr : G.IsLogRadius r) (hG : G.LieInput)
    [ConnectedSpace G.carrier] {L : ℕ} (hL : 3 ≤ L) (T : MinimiserThresholds) :
    ∃ K : MinimiserConstants G r L, T.Holds K ∧ K.IsCriticalOrbit hr hG :=
  let ⟨K, hT, hK⟩ := exists_isMinimalOrbit hr hG hL T
  ⟨K, hT, hK.isCriticalOrbit⟩

/-! ### Consequences on a support -/

namespace MinimiserConstants

variable {L : ℕ} (K : MinimiserConstants G r L) {hr : G.IsLogRadius r} {hG : G.LieInput}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {heM₁ : K.eM₁ ≤ S.mT + S.k}

/-- `B₃ ε₁ < a^v_0` for `ε₁ ≤ a^v_1`. -/
theorem B₃_mul_lt_a₀v {ε₁ : ℝ} (hε₁ : ε₁ ≤ K.a₁v) : K.B₃ * ε₁ < K.a₀v := by
  have := K.two_mul_B₃_mul_a₁v_le
  have := K.a₁v_pos
  have := K.one_le_B₃
  nlinarith

/-- `B₃ ε₁ ≤ criticalMarginConst G L` for `ε₁ ≤ a^v_1`. -/
theorem B₃_mul_le_criticalMarginConst {ε₁ : ℝ} (hε₁ : ε₁ ≤ K.a₁v) :
    K.B₃ * ε₁ ≤ criticalMarginConst G L :=
  (mul_le_mul_of_nonneg_left hε₁ K.B₃_nonneg).trans
    K.B₃_mul_a₁v_le_criticalMarginConst

/-- **A minimal field in `𝔘_W(B₃ ε₁)` is critical** (the remark after `thm:minimiser`, with
`lem:critical`(ii) and its last statement for supports): at the numbers of the theorem, for a
sequence which fits them and a support `W`, a field `U ∈ 𝔘_W(B₃ ε₁)`, `ε₁ ≤ a^v_1`, which is
minimal in `𝔘_W(a^v_0) ∩ 𝔙_W(V)` is critical there. -/
theorem isCritical_of_isMinimal [ConnectedSpace G.carrier] (hK : K.Fits D)
    (W : D.Support K.eM₁ heM₁ K.R₂) {V : Data G S}
    {ε₁ : ℝ} (hε₁ : ε₁ ≤ K.a₁v) {U : SupportField G W.sites}
    (hmin : IsMinimal hr D W.sites hG K.a₀v V U)
    (hU : U ∈ regularFields D W.sites hG (K.B₃ * ε₁)) :
    IsCritical hr D W.sites hG K.a₀v V U := by
  have hL := hK.L_eq
  subst hL
  exact W.isCritical_of_isMinimal hK.two_le_R₂_mul hmin hK.four_mul_L_le K.a₀v_pos
    hK.a₀v_le_regAvgSmallConst (K.B₃_mul_lt_a₀v hε₁) (K.B₃_mul_le_criticalMarginConst hε₁) hU

variable {K}

/-- **`thm:minimiser`(ii) from a minimal field in `𝔘_W(B₃ ε₁)`** (the remark after
`thm:minimiser`): at the numbers of the theorem, on a support, the critical fields in
`𝔘_W(a^v_0) ∩ 𝔙_W(V)` form the orbit under `𝒢_𝐁` of any minimal field in `𝔘_W(B₃ ε₁)`. -/
theorem IsCriticalOrbit.isCritical_iff_mem_orbit (h : K.IsCriticalOrbit hr hG)
    [ConnectedSpace G.carrier] (hK : K.Fits D)
    (W : D.Support K.eM₁ heM₁ K.R₂) {V : Data G S}
    {ε₁ : ℝ} (hε₁₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ K.a₁v) (hV : IsRegularData hr D W.sites V ε₁)
    {U : SupportField G W.sites} (hmin : IsMinimal hr D W.sites hG K.a₀v V U)
    (hU : U ∈ regularFields D W.sites hG (K.B₃ * ε₁)) (U' : SupportField G W.sites) :
    IsCritical hr D W.sites hG K.a₀v V U' ↔ U' ∈ MulAction.orbit (D.detGauges G) U :=
  (h D hK heM₁ W).isCritical_iff_mem_orbit hε₁₀ hε₁ hV
    (K.isCritical_of_isMinimal hK W hε₁ hmin hU) U'

/-- **The minimal fields in `𝔘_W(B₃ ε₁)` form one orbit of `𝒢_𝐁`** (the remark after
`thm:minimiser`, on a support): the part of (i′) which the Core proves. -/
theorem IsCriticalOrbit.mem_orbit_of_isMinimal (h : K.IsCriticalOrbit hr hG)
    [ConnectedSpace G.carrier] (hK : K.Fits D)
    (W : D.Support K.eM₁ heM₁ K.R₂) {V : Data G S}
    {ε₁ : ℝ} (hε₁₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ K.a₁v) (hV : IsRegularData hr D W.sites V ε₁)
    {U U' : SupportField G W.sites} (hmin : IsMinimal hr D W.sites hG K.a₀v V U)
    (hU : U ∈ regularFields D W.sites hG (K.B₃ * ε₁))
    (hmin' : IsMinimal hr D W.sites hG K.a₀v V U')
    (hU' : U' ∈ regularFields D W.sites hG (K.B₃ * ε₁)) :
    U' ∈ MulAction.orbit (D.detGauges G) U :=
  (h.isCritical_iff_mem_orbit hK W hε₁₀ hε₁ hV hmin hU U').1
    (K.isCritical_of_isMinimal hK W hε₁ hmin' hU')

/-- **`thm:minimiser`(ii) with upstream's critical configurations** (`def:support`(iii)): at the
numbers of the theorem, on a support, the fields whose supported configuration is a critical
configuration of upstream's supported problem with the constant `a^v_0` (`IsSupportedCritical`:
`SupportedDataFibre`, `SupportedRegularField`, `SupportedCriticalField`) form the orbit under
`𝒢_𝐁` of any minimal field in `𝔘_W(B₃ ε₁)`. -/
theorem IsCriticalOrbit.supported_iff_mem_orbit (h : K.IsCriticalOrbit hr hG)
    [ConnectedSpace G.carrier] (hK : K.Fits D)
    (W : D.Support K.eM₁ heM₁ K.R₂) {V : Data G S}
    {ε₁ : ℝ} (hε₁₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ K.a₁v) (hV : IsRegularData hr D W.sites V ε₁)
    {U : SupportField G W.sites} (hmin : IsMinimal hr D W.sites hG K.a₀v V U)
    (hU : U ∈ regularFields D W.sites hG (K.B₃ * ε₁)) (U' : SupportField G W.sites) :
    IsSupportedCritical D W.sites hG K.a₀v V U' ↔ U' ∈ MulAction.orbit (D.detGauges G) U := by
  have hRM₂ : 2 * S.L ≤ R * S.L ^ e := hK.two_mul_L_le
  rw [← isCritical_iff_supported hRM₂ (W.supportCollar hK.two_le_R₂_mul) K.a₀v_pos.le
    hK.a₀v_le_regAvgSmallConst]
  exact h.isCritical_iff_mem_orbit hK W hε₁₀ hε₁ hV hmin hU U'

/-- **`MinimalOrbit` at the numbers of the theorem**: on every support of every sequence which
fits them. -/
theorem IsMinimalOrbit.minimalOrbit (h : K.IsMinimalOrbit hr hG) (hK : K.Fits D)
    (W : D.Support K.eM₁ heM₁ K.R₂) : MinimalOrbit hr D W.sites hG K.a₀v K.a₁v K.B₃ :=
  h D hK heM₁ W

/-- **`thm:minimiser`(i), (ii) on the torus**, the statement of the Core before `thm:support`: the
case `W = 𝕋` of `IsCriticalOrbit`.  On the torus our problem is upstream's
(`Core/TorusProblemBridge.lean`). -/
theorem IsCriticalOrbit.criticalOrbit_univ (h : K.IsCriticalOrbit hr hG) (hK : K.Fits D) :
    CriticalOrbit hr D Finset.univ hG K.a₀v K.a₁v K.B₃ :=
  have he := DomainSeq.FitsBlock.eM₁_le_add hK
  h D hK he (DomainSeq.Support.univ D _ he _)

/-- **`thm:minimiser`(i), (ii), (i′) on the torus**: the case `W = 𝕋` of `IsMinimalOrbit`, the
minimal orbit of the torus of every sequence which fits the numbers. -/
theorem IsMinimalOrbit.minimalOrbit_univ (h : K.IsMinimalOrbit hr hG) (hK : K.Fits D) :
    MinimalOrbit hr D Finset.univ hG K.a₀v K.a₁v K.B₃ :=
  have he := DomainSeq.FitsBlock.eM₁_le_add hK
  h D hK he (DomainSeq.Support.univ D _ he _)

end MinimiserConstants

/-! ### The problem of a cube -/

namespace MinimiserConstants

variable {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {C : CubeSystem} {eMc : ℕ} {heMc : eMc ≤ C.mT} {j : ℕ} {hj : j ≤ C.k}
  {c : (C.s j hj).Idx}

/-- **The sequences with a block size at least `M_c` fit the numbers** of `thm:minimiser`, for
`R₂ M₁ ≤ M_c`: in particular the sequences of the labels, whose block size is `M ≥ L² M₂ ≥ M_c`
(`CubeSystem.eM₂_add_two_le`). -/
theorem fits_of_le (hL : C.L = L) (heMc : eMc ≤ C.mT)
    (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) {e : ℕ} {he : e ≤ C.mT} {R : ℕ} (hR : 0 < R)
    (hle : eMc ≤ e) (D : DomainSeq C.toScales e he R) : K.Fits D := by
  have h₁ : C.L ^ eMc ≤ C.L ^ e := Nat.pow_le_pow_right C.L_pos hle
  subst hL
  exact
    { L_eq := rfl
      eM₁_le := (K.eM₁_le_of_mul_le hMc).trans hle
      R₂_mul_le := (hMc.trans h₁).trans (Nat.le_mul_of_pos_left _ hR)
      ten_mul_lt := K.ten_mul_lt_of_mul_le hMc heMc }

/-- **The minimal sequence of a cube fits the numbers of the theorem** (Core,
`def:cube-minimiser`(ii) with the distance `M₁`): for `R₂ M₁ ≤ M_c` (the Core has
`M_c ≥ L R₂ M₁`, `eq:layer-condition`), the minimal sequence of `□^{∼4}` of the order `j`, with
the block size `M_c` and the separation `27`, fits `K`. -/
theorem fits_cubeSeq (hL : C.L = L) (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) :
    K.Fits (cubeSeq C eMc K.M₁ heMc j hj c) :=
  fits_of_le hL heMc hMc (by norm_num) le_rfl _

/-- **`MinimalOrbit` for the problem of a cube** (Core, `def:cube-minimiser`(ii): the minimal
configuration on the support `□^{∼4}` by `thm:support`): at the numbers of the theorem, for the
minimal sequence of `□^{∼4}` of the order `j` with the distance `M₁` and a block size `M_c` with
`R₂ M₁ ≤ M_c` (the Core has `M_c ≥ L R₂ M₁`, `eq:layer-condition`) and `M_c ≤ M₂`
(`def:parameters`); `□^{∼4}` is a support of it (`cubeSeqSupport`). -/
theorem IsMinimalOrbit.minimalOrbit_cubeSeq (h : K.IsMinimalOrbit hr hG) (hL : C.L = L)
    (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) :
    MinimalOrbit hr (cubeSeq C eMc K.M₁ heMc j hj c) (cubeSupport C j hj c 4) hG K.a₀v
      K.a₁v K.B₃ := by
  have hK := fits_cubeSeq (heMc := heMc) (hj := hj) (c := c) hL hMc
  subst hL
  exact h.minimalOrbit hK (heM₁ := DomainSeq.FitsBlock.eM₁_le_add hK)
    (cubeSeqSupport C K.R₂_pos hMc hM₂)

/-- **The plaquette test of a cube is the Core's `f_□`** (`def:cube-minimiser`(ii),
`eq:plaquette-test`): at the numbers of the theorem, for data regular with the constant
`a^v_1`, `R₂ M₁ ≤ M_c` and `M_c ≤ M₂`, `f_□(V_j) = φ(U)` for every minimal field `U`, in
particular for the minimal configuration `U_{j,□}(V_j)` in the axial gauge. -/
theorem IsMinimalOrbit.cubeTest_eq_of_isMinimal (h : K.IsMinimalOrbit hr hG) (hL : C.L = L)
    (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) {V : GField G (C.cellNum j)}
    (hreg : IsRegularCubeData C hr eMc K.M₁ heMc j hj c K.a₁v V)
    {U : SupportField G (cubeSupport C j hj c 4)}
    (hU : IsMinimal hr (cubeSeq C eMc K.M₁ heMc j hj c) (cubeSupport C j hj c 4) hG
      K.a₀v (cubeData C hr j hj V) U) :
    cubeTest C hr eMc K.M₁ heMc j hj c hG K.a₀v K.a₁v V = cubeTestValue C j hj c U := by
  have hO := h.minimalOrbit_cubeSeq (heMc := heMc) (hj := hj) (c := c) hL hMc hM₂
  subst hL
  exact cubeTest_eq_of_isMinimal_of_small hr C hO (K.two_mul_L_le_of_mul_le hMc) K.a₀v_pos.le
    K.a₀v_le_regAvgSmallConst K.a₁v_pos.le hreg hU

/-- **The plaquette test of a cube is finite and attained**: under the hypotheses of
`IsMinimalOrbit.cubeTest_eq_of_isMinimal`, a minimal field `U ∈ 𝔘_W(B₃ a^v_1)` exists and
`f_□(V_j) = φ(U) < ∞`. -/
theorem IsMinimalOrbit.exists_cubeTest_eq (h : K.IsMinimalOrbit hr hG) (hL : C.L = L)
    (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) {V : GField G (C.cellNum j)}
    (hreg : IsRegularCubeData C hr eMc K.M₁ heMc j hj c K.a₁v V) :
    ∃ U ∈ regularFields (cubeSeq C eMc K.M₁ heMc j hj c) (cubeSupport C j hj c 4) hG
        (K.B₃ * K.a₁v),
      IsMinimal hr (cubeSeq C eMc K.M₁ heMc j hj c) (cubeSupport C j hj c 4) hG K.a₀v
        (cubeData C hr j hj V) U ∧
      cubeTest C hr eMc K.M₁ heMc j hj c hG K.a₀v K.a₁v V = cubeTestValue C j hj c U ∧
      cubeTest C hr eMc K.M₁ heMc j hj c hG K.a₀v K.a₁v V ≠ ⊤ := by
  have hO := h.minimalOrbit_cubeSeq (heMc := heMc) (hj := hj) (c := c) hL hMc hM₂
  subst hL
  exact WilsonLoop.exists_cubeTest_eq hO K.a₁v_pos.le hreg
    (cubeConstraintSet_subset_avgDomainOn hr C (K.two_mul_L_le_of_mul_le hMc) K.a₀v_pos.le
      K.a₀v_le_regAvgSmallConst V)

end MinimiserConstants

end WilsonLoop

end CoreLean
