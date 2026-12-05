import CoreLean.WilsonLoop.Core.CubeCollar

/-!
# The minimal orbit — `thm:minimiser` and `thm:support` of the Core

`thm:minimiser` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, l.5604, proof l.6887)
chooses numbers `M₁`, `R₂`, `a^v_0`, `a^v_1`, `B₃`, depending on `L` and `G` only, such that for
every sequence of domains with the block size `M₁` and a separation `R ≥ R₂`, and all data `V`
regular with a constant `ε₁ ≤ a^v_1`:

* (i) there is `U ∈ 𝔘(B₃ ε₁) ∩ 𝔙(V)` minimal in `𝔘(a^v_0) ∩ 𝔙(V)`;
* (ii) the critical configurations in `𝔘(a^v_0) ∩ 𝔙(V)` form exactly the orbit of `U` under
  `𝒢_𝐁`.

`thm:support` (l.7026) says that the theorem holds with the same numbers on every support `W`
(`def:support`), with `𝔘_W`, `𝔙_W`, `A_W` and the gauge transformations of the sites of `W`.  This
file states the two theorems together, at the generality of the support, as
`CoreLean.WilsonLoop.exists_isCriticalOrbit`, with a `sorry`: they are the root of the minimiser
branch of the proof.  It states the extension (i′) (the minimal fields form one orbit) as
`CoreLean.WilsonLoop.exists_isMinimalOrbit`, also with a `sorry`, and derives from these what the
rest of the library uses: the hypothesis `CoreLean.WilsonLoop.MinimalOrbit` of
`Core/MinimalOrbit.lean` at the Core's numbers, the part of (i′) which the Core proves, the
statements with upstream's supported critical fields, and the problem of a cube.

## Main definitions

* `CoreLean.WilsonLoop.MinimiserConstants`: the numbers of `thm:minimiser` with the relations
  among them which the statement asserts; `CoreLean.WilsonLoop.MinimiserConstants.M₁` is
  `M₁ = L^{eM₁}`.
* `CoreLean.WilsonLoop.MinimiserConstants.Fits`: a sequence of domains fits the numbers (`S.L = L`,
  block size `≥ M₁`, `RM ≥ R₂ M₁`, `20 M₁ a_k < ℓ_𝕋`).
* `CoreLean.WilsonLoop.MinimiserConstants.HoldsOnSupports`: a property holds on every support of
  every sequence which fits the numbers.
* `CoreLean.WilsonLoop.MinimiserConstants.IsCriticalOrbit`: the conclusion (i), (ii) of
  `thm:minimiser` with `thm:support` at these numbers, for every sequence and every support.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit`: the same with (i′).

## Main statements

* `CoreLean.WilsonLoop.exists_isCriticalOrbit`: `thm:minimiser`(i), (ii) and `thm:support`
  (`sorry`).
* `CoreLean.WilsonLoop.exists_isMinimalOrbit`: the same with (i′) (`sorry`); it implies
  `exists_isCriticalOrbit`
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
* **The size of the torus.**  The remark before `thm:walks` (l.2868) supposes `20 M a_k < ℓ_𝕋`
  in the walk expansions and every statement which uses them; `thm:minimiser` uses
  `thm:propagators` at the block size `M₁`, so `MinimiserConstants.Fits` asks
  `10 L^{eM₁} < L^{m_𝕋}` (the same in units of `a₀`).  For the cube it follows from
  `R₂ M₁ ≤ M_c ≤ L^{m_𝕋}`.
* **`M₁`.**  The Core takes `M₁` from `thm:propagators` (`M₁ ≥ 10`), increased to a power of `L`;
  `thm:propagators` is not formalised, so `M₁ = L^{eM₁}` is one of the chosen numbers, with
  `M₁ ≥ 10` and `M₁ ≥ L²` (`def:support`).  Likewise `R₂ ≥ R₁ ≥ 21 L`.
* **The relations among the numbers.**  `MinimiserConstants` records those of the statement which
  are expressible here: `a^v_0, a^v_1 > 0`, `B₃ ≥ 1`, `2 B₃ a^v_1 ≤ a^v_0`.  The Core's
  `a^v_0 ≤ L⁻² c'₄` and `B₃ a^v_1 ≤ c_b` appear as `a^v_0 ≤ c₂` (`regAvgSmallConst`, implied by
  `L⁻² c'₄ ≤ c₂`) and `B₃ a^v_1 ≤ criticalMarginConst G L`, the threshold of upstream's
  `lem:critical`; since the conclusion only weakens when `a^v_1` decreases, the second is a
  consequence of the Core's statement for a smaller `a^v_1`.  The relations with the numbers of
  unformalised results (`ϱ_b`, `c'₅`, `c₅`, `a₅`, `C_pf`, `C_J`, `B₅`, `C'₃`,
  `eq:minimiser-constants`) are omitted (ledger #93).  Those which are upper bounds on `a^v_1`
  or lower bounds on `M₁`, `R₂` (`R₂ ≥ R₁`, `R₂ M₁ ≥ ϱ_b`, `eq:minimiser-constants` at fixed
  `a^v_0`) are restored by `HoldsOnSupports.mono`.  The two upper bounds on `a^v_0`,
  `(20L + 3R₁) M₁ L³ a^v_0 ≤ c'₅` and `2(M₁ + 1) C_pf a^v_0 ≤ min{c₅, a₅}`, are not: they need
  `a^v_0` to decrease, which these lemmas do not cover (it needs the gauge invariance of
  `𝔘_W`).
* **(iii), (iv)** of `thm:minimiser` (regularity of the minimiser on cubes, in an axial gauge) are
  not stated here: they need the norms of `1`-forms on cubes of the covering space.
* **(i′).**  The Core states (ii) for the critical fields.  Its remark after the theorem derives
  from (ii) and `lem:critical`(ii) that the minimal fields *in `𝔘(B₃ ε₁)`* form the orbit
  (`IsCriticalOrbit.mem_orbit_of_isMinimal` here).  That *all* minimal fields in
  `𝔘(a^v_0) ∩ 𝔙(V)` do, which the definition of the minimiser of a cube (`def:cube-minimiser`(ii),
  "the minimal configuration ... in the axial gauge") and our `cubeTest` use, is not stated in the
  Core; it follows from the strictness of the minimum in the proof of (i) (l.6908,
  `lem:slice-convexity`, `lem:admissible-explicit`(iii)).  It is the separate statement
  `exists_isMinimalOrbit`, so that `exists_isCriticalOrbit`, the Core's statement, does not depend
  on it.
* **Gauge transformations.**  The Core's `𝒢_𝐁` on a support consists of the gauge
  transformations of the sites of `W` trivial on `𝐁`; ours (`DomainSeq.detGauges`) are those of
  all fine sites trivial on `𝐁`.  `SupportField.gauge` reads a transformation on the sites of `W`
  only, and every transformation of the sites of `W` extends by `1`, so the orbits are the same.
* **Upstream's pieces.**  Upstream (`CoreLean.RetainedVariational`, `CoreLean.WalkLocal`) proves
  much of the chain below `thm:minimiser`; the docstring of `exists_isCriticalOrbit` lists the
  files and lemmas, and what is missing for a proof.

## References

* Core, `thm:minimiser` and the remark after it, `thm:support`, `def:support`, `lem:critical`,
  `def:minimal-sequence` and the remark after it, `def:cube-minimiser`(ii), `eq:layer-condition`.
-/

open scoped ENNReal

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open RetainedVariational

/-! ### The numbers of the theorem -/

variable (G : GaugeGroup N) [CompactSpace G.carrier] [NeZero N] (r : ℝ) (L : ℕ)

/-- **The numbers of `thm:minimiser`** (Core, l.5604): `M₁ = L^{eM₁}` (`MinimiserConstants.M₁`),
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

theorem M₁_pos : 0 < K.M₁ := pow_pos (by have := K.one_lt_L; omega) _

/-- `R₂ > 0`. -/
theorem R₂_pos : 0 < K.R₂ := by
  have := K.twentyOne_mul_le_R₂
  have := K.one_lt_L
  omega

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
after it): `S.L = L`, the block size `L^e` is at least `M₁`, the separation satisfies
`R L^e ≥ R₂ M₁`, and `20 M₁ a_k < ℓ_𝕋`, that is `10 M₁ < L^{m_𝕋}` in units of `a₀` (the remark
before `thm:walks`, l.2868).

A sequence with the block size `M = L^e ≥ M₁` and `RM ≥ R₂ M₁` is one with the block size `M₁` and
the separation `RM/M₁ ≥ R₂`; `M = M₁`, `R ≥ R₂` is the statement of the theorem.  The condition
`20 M₁ a_k < ℓ_𝕋` is the standing assumption of the remark before `thm:walks` for the walk
expansions "and every statement which uses them": the proof of `thm:minimiser` uses
`thm:propagators` (l.2169) at the block size `M₁` through `lem:plaquette-fields`. -/
structure Fits {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) : Prop where
  /-- The scale factor of the sequence is `L`. -/
  L_eq : S.L = L
  /-- The block size `L^e` is at least `M₁`. -/
  eM₁_le : K.eM₁ ≤ e
  /-- `R L^e ≥ R₂ M₁`. -/
  R₂_mul_le : K.R₂ * K.M₁ ≤ R * S.L ^ e
  /-- `20 M₁ a_k < ℓ_𝕋`, in units of `a₀`. -/
  ten_mul_lt : 10 * K.M₁ < S.L ^ S.mT

variable {K} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}

/-- A sequence which fits numbers with a larger `M₁` and `R₂` fits `K`. -/
theorem Fits.of_le {K' : MinimiserConstants G r L} (h : K'.Fits D) (he : K.eM₁ ≤ K'.eM₁)
    (hR : K.R₂ ≤ K'.R₂) : K.Fits D where
  L_eq := h.L_eq
  eM₁_le := he.trans h.eM₁_le
  R₂_mul_le := (Nat.mul_le_mul hR (Nat.pow_le_pow_right (by have := K.one_lt_L; omega) he)).trans
    h.R₂_mul_le
  ten_mul_lt :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := K.one_lt_L; omega) he))
      h.ten_mul_lt

theorem Fits.eM₁_le_add (h : K.Fits D) : K.eM₁ ≤ S.mT + S.k := by
  have := h.eM₁_le
  omega

/-- `R₂ M₁ ≥ 2` in the units of the sequence. -/
theorem Fits.two_le_R₂_mul (h : K.Fits D) : 2 ≤ K.R₂ * S.L ^ K.eM₁ :=
  h.L_eq ▸ K.two_le_R₂_mul_M₁

/-- `RM ≥ 4L` for the sequences of the theorem (the remark after `thm:minimiser`: `RM₁ ≥ 4L`
because `R ≥ R₂ ≥ R₁`). -/
theorem Fits.four_mul_L_le (h : K.Fits D) : 4 * S.L ≤ R * S.L ^ e := by
  obtain ⟨hL, -, hRM, -⟩ := h
  subst hL
  have h21 := K.twentyOne_mul_le_R₂
  have := K.M₁_pos
  nlinarith

/-- `a^v_0 ≤ c₂` in the units of the sequence. -/
theorem Fits.a₀v_le_regAvgSmallConst (h : K.Fits D) : K.a₀v ≤ regAvgSmallConst G r S.L :=
  h.L_eq ▸ K.a₀v_le_regAvgSmallConst

variable (K)

/-- **A property holds on every support at the numbers `K`**: `P D W a^v_0 a^v_1 B₃` holds for
every sequence of domains `D` which fits `K` (`MinimiserConstants.Fits`) and every support `W` of
it for `M₁` and `R₂` (`def:support`), at the numbers `a^v_0`, `a^v_1`, `B₃` of `K`.  This is the
shape of the conclusion of `thm:minimiser` with `thm:support`. -/
def HoldsOnSupports
    (P : ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R], DomainSeq S e he R →
      Finset (Site S.size) → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] (D : DomainSeq S e he R), K.Fits D →
    ∀ (heM₁ : K.eM₁ ≤ S.mT + S.k) (W : D.Support K.eM₁ heM₁ K.R₂),
      P D W.sites K.a₀v K.a₁v K.B₃

variable {K}

/-- **Monotonicity in the numbers**: a property which only weakens when `a^v_1` decreases and
holds on every support at the numbers `K` holds at numbers `K'` with a larger `M₁` and `R₂`, a
smaller `a^v_1`, and the same `a^v_0` and `B₃` (the sequences, supports and data for `K'` are among
those for `K`). -/
theorem HoldsOnSupports.mono
    {P : ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R], DomainSeq S e he R →
      Finset (Site S.size) → ℝ → ℝ → ℝ → Prop}
    (hP : ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)
      (W : Finset (Site S.size)) (a₀ a₁ a₁' B : ℝ), a₁' ≤ a₁ → P D W a₀ a₁ B → P D W a₀ a₁' B)
    {K' : MinimiserConstants G r L} (h : K.HoldsOnSupports P) (he : K.eM₁ ≤ K'.eM₁)
    (hR : K.R₂ ≤ K'.R₂) (ha₀ : K'.a₀v = K.a₀v) (ha₁ : K'.a₁v ≤ K.a₁v) (hB : K'.B₃ = K.B₃) :
    K'.HoldsOnSupports P := by
  intro S e he' R _ D hK heM₁ W
  rw [ha₀, hB]
  exact hP D _ _ _ _ _ ha₁ (h D (hK.of_le he hR) (by omega) (W.mono he hR))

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

/-- **Monotonicity in the numbers** for `IsCriticalOrbit` (`HoldsOnSupports.mono`).  The relations
among the numbers which `MinimiserConstants` omits (with the numbers of unformalised results)
that are upper bounds on `a^v_1` or lower bounds on `M₁`, `R₂` can be restored this way; the two
upper bounds on `a^v_0` cannot, since `a^v_0` is kept fixed (ledger #93). -/
theorem IsCriticalOrbit.mono {K' : MinimiserConstants G r L} (h : K.IsCriticalOrbit hr hG)
    (he : K.eM₁ ≤ K'.eM₁) (hR : K.R₂ ≤ K'.R₂) (ha₀ : K'.a₀v = K.a₀v) (ha₁ : K'.a₁v ≤ K.a₁v)
    (hB : K'.B₃ = K.B₃) : K'.IsCriticalOrbit hr hG :=
  HoldsOnSupports.mono (P := fun D W ↦ CriticalOrbit hr D W hG)
    (fun _ _ _ _ _ _ h H ↦ CriticalOrbit.mono H h) h he hR ha₀ ha₁ hB

/-- **Monotonicity in the numbers** for `IsMinimalOrbit` (`HoldsOnSupports.mono`). -/
theorem IsMinimalOrbit.mono {K' : MinimiserConstants G r L} (h : K.IsMinimalOrbit hr hG)
    (he : K.eM₁ ≤ K'.eM₁) (hR : K.R₂ ≤ K'.R₂) (ha₀ : K'.a₀v = K.a₀v) (ha₁ : K'.a₁v ≤ K.a₁v)
    (hB : K'.B₃ = K.B₃) : K'.IsMinimalOrbit hr hG :=
  HoldsOnSupports.mono (P := fun D W ↦ MinimalOrbit hr D W hG)
    (fun _ _ _ _ _ _ h H ↦ MinimalOrbit.mono H h) h he hR ha₀ ha₁ hB

end MinimiserConstants

/-! ### The theorems of the Core -/

variable {G r}

/-- **The minimal orbit** (Core, `thm:minimiser`(i), (ii), l.5604, proof l.6887, on a support by
`thm:support`, l.7026).  For a compact connected gauge group (the standing assumption of the
Core) with a logarithm radius `r_G` and a Lie input, and for `L ≥ 3`, there are numbers `M₁`,
`R₂`, `a^v_0`, `a^v_1`, `B₃` (`MinimiserConstants`) such that for every sequence of domains which
fits them (a block size `M ≥ M₁`, `RM ≥ R₂ M₁`, `20 M₁ a_k < ℓ_𝕋`; `MinimiserConstants.Fits`),
every support `W`, and all data regular on `W` with a constant `ε₁ ≤ a^v_1`: (i) there is
`U ∈ 𝔘_W(B₃ ε₁) ∩ 𝔙_W(V)` minimal in `𝔘_W(a^v_0) ∩ 𝔙_W(V)`; (ii) the critical configurations in
`𝔘_W(a^v_0) ∩ 𝔙_W(V)` form exactly the orbit of `U` under `𝒢_𝐁`.

`exists_isMinimalOrbit` implies this theorem (`MinimiserConstants.IsMinimalOrbit.isCriticalOrbit`):
a proof of that one proves both.

The proof (Core, l.6887) is an induction over the truncated sequences, each step a fixed point
(`lem:nearby-critical`, `thm:critical`) in the Landau gauge, minimality by `lem:slice-convexity`,
and uniqueness by `thm:critical`(ii), (iii) and `lem:admissible-explicit`(iii).  Upstream's proved
pieces (namespaces `CoreLean.RetainedVariational`, `CoreLean.WalkLocal`):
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
Missing: `prop:fixed-points`, `def:background-field`, `thm:critical`, `lem:slice-convexity`,
`lem:critical-regular`, `lem:data-extension` and `lem:nearby-critical` on the lattice, and the
induction over the truncated sequences.

Departures from the source: (iii) and (iv) of `thm:minimiser` are not stated (ledger #92); when
they are added they must be a further conjunct on the same numbers `K`, not a separate
existential.  The relations among the numbers which involve the numbers of unformalised results
are omitted (#93); those bounding `a^v_1` from above or `M₁`, `R₂` from below can be restored by
`IsCriticalOrbit.mono`, the two upper bounds on `a^v_0` not yet.  `M₁` is one of the chosen
numbers rather than the number of `thm:propagators` (#94).  `c₂` and `criticalMarginConst G L`
stand for `L⁻² c'₄` and `c_b` (#65).  The condition `20 M₁ a_k < ℓ_𝕋` of the remark before
`thm:walks` is part of `MinimiserConstants.Fits`. -/
theorem exists_isCriticalOrbit (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) {L : ℕ} (hL : 3 ≤ L) :
    ∃ K : MinimiserConstants G r L, K.IsCriticalOrbit hr hG := by
  sorry

/-- **The minimal orbit with the orbit of the minimisers** (Core, `thm:minimiser`(i), (ii) with
`thm:support`, and the statement (i′): the minimal fields in `𝔘_W(a^v_0) ∩ 𝔙_W(V)` form one orbit
of `𝒢_𝐁`).  (i′) is not stated in the Core, which uses it in `def:cube-minimiser`(ii); it follows
from the strictness of the minimum in the proof of (i) (l.6908, `lem:slice-convexity`) and
`lem:admissible-explicit`(iii).

This theorem implies `exists_isCriticalOrbit` (`MinimiserConstants.IsMinimalOrbit.isCriticalOrbit`),
so a collaborator proves this one only; the Core's own statement `exists_isCriticalOrbit` is kept
separate so that it does not depend on (i′).  The upstream pieces to use are listed in the
docstring of `exists_isCriticalOrbit`; for (i′), add the strictness of the minimum
(`CoreLean/SliceConvexity.lean`) and the axial representative (`retained_axial_representative`).
Its other departures from the source are those of `exists_isCriticalOrbit` (ledger #92, #93, #94,
#65), with `IsMinimalOrbit.mono` in place of `IsCriticalOrbit.mono`; (iii) and (iv), when added,
must be a further conjunct on the same `K`. -/
theorem exists_isMinimalOrbit (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) {L : ℕ} (hL : 3 ≤ L) :
    ∃ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG := by
  sorry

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
  (mul_le_mul_of_nonneg_left hε₁ (zero_le_one.trans K.one_le_B₃)).trans
    K.B₃_mul_a₁v_le_criticalMarginConst

/-- **A minimal field in `𝔘_W(B₃ ε₁)` is critical** (the remark after `thm:minimiser`, with
`lem:critical`(ii) and its last statement for supports): at the numbers of the theorem, for a
sequence which fits them and a support `W`, a field `U ∈ 𝔘_W(B₃ ε₁)`, `ε₁ ≤ a^v_1`, which is
minimal in `𝔘_W(a^v_0) ∩ 𝔙_W(V)` is critical there. -/
theorem isCritical_of_isMinimal (hconn : IsConnected (G.carrier : Set GLN)) (hK : K.Fits D)
    (W : D.Support K.eM₁ heM₁ K.R₂) {V : Data G S}
    {ε₁ : ℝ} (hε₁ : ε₁ ≤ K.a₁v) {U : SupportField G W.sites}
    (hmin : IsMinimal hr D W.sites hG K.a₀v V U)
    (hU : U ∈ regularFields D W.sites hG (K.B₃ * ε₁)) :
    IsCritical hr D W.sites hG K.a₀v V U := by
  have hL := hK.L_eq
  subst hL
  exact W.isCritical_of_isMinimal hK.two_le_R₂_mul hmin hconn hK.four_mul_L_le K.a₀v_pos
    hK.a₀v_le_regAvgSmallConst (K.B₃_mul_lt_a₀v hε₁) (K.B₃_mul_le_criticalMarginConst hε₁) hU

variable {K}

/-- **`thm:minimiser`(ii) from a minimal field in `𝔘_W(B₃ ε₁)`** (the remark after
`thm:minimiser`): at the numbers of the theorem, on a support, the critical fields in
`𝔘_W(a^v_0) ∩ 𝔙_W(V)` form the orbit under `𝒢_𝐁` of any minimal field in `𝔘_W(B₃ ε₁)`. -/
theorem IsCriticalOrbit.isCritical_iff_mem_orbit (h : K.IsCriticalOrbit hr hG)
    (hconn : IsConnected (G.carrier : Set GLN)) (hK : K.Fits D)
    (W : D.Support K.eM₁ heM₁ K.R₂) {V : Data G S}
    {ε₁ : ℝ} (hε₁ : ε₁ ≤ K.a₁v) (hV : IsRegularData hr D W.sites V ε₁)
    {U : SupportField G W.sites} (hmin : IsMinimal hr D W.sites hG K.a₀v V U)
    (hU : U ∈ regularFields D W.sites hG (K.B₃ * ε₁)) (U' : SupportField G W.sites) :
    IsCritical hr D W.sites hG K.a₀v V U' ↔ U' ∈ MulAction.orbit (D.detGauges G) U :=
  (h D hK heM₁ W).isCritical_iff_mem_orbit hε₁ hV
    (K.isCritical_of_isMinimal hconn hK W hε₁ hmin hU) U'

/-- **The minimal fields in `𝔘_W(B₃ ε₁)` form one orbit of `𝒢_𝐁`** (the remark after
`thm:minimiser`, on a support): the part of (i′) which the Core proves. -/
theorem IsCriticalOrbit.mem_orbit_of_isMinimal (h : K.IsCriticalOrbit hr hG)
    (hconn : IsConnected (G.carrier : Set GLN)) (hK : K.Fits D)
    (W : D.Support K.eM₁ heM₁ K.R₂) {V : Data G S}
    {ε₁ : ℝ} (hε₁ : ε₁ ≤ K.a₁v) (hV : IsRegularData hr D W.sites V ε₁)
    {U U' : SupportField G W.sites} (hmin : IsMinimal hr D W.sites hG K.a₀v V U)
    (hU : U ∈ regularFields D W.sites hG (K.B₃ * ε₁))
    (hmin' : IsMinimal hr D W.sites hG K.a₀v V U')
    (hU' : U' ∈ regularFields D W.sites hG (K.B₃ * ε₁)) :
    U' ∈ MulAction.orbit (D.detGauges G) U :=
  (h.isCritical_iff_mem_orbit hconn hK W hε₁ hV hmin hU U').1
    (K.isCritical_of_isMinimal hconn hK W hε₁ hmin' hU')

/-- **`thm:minimiser`(ii) with upstream's critical configurations** (`def:support`(iii)): at the
numbers of the theorem, on a support, the fields whose supported configuration is a critical
configuration of upstream's supported problem with the constant `a^v_0` (`IsSupportedCritical`:
`SupportedDataFibre`, `SupportedRegularField`, `SupportedCriticalField`) form the orbit under
`𝒢_𝐁` of any minimal field in `𝔘_W(B₃ ε₁)`. -/
theorem IsCriticalOrbit.supported_iff_mem_orbit (h : K.IsCriticalOrbit hr hG)
    (hconn : IsConnected (G.carrier : Set GLN)) (hK : K.Fits D)
    (W : D.Support K.eM₁ heM₁ K.R₂) {V : Data G S}
    {ε₁ : ℝ} (hε₁ : ε₁ ≤ K.a₁v) (hV : IsRegularData hr D W.sites V ε₁)
    {U : SupportField G W.sites} (hmin : IsMinimal hr D W.sites hG K.a₀v V U)
    (hU : U ∈ regularFields D W.sites hG (K.B₃ * ε₁)) (U' : SupportField G W.sites) :
    IsSupportedCritical D W.sites hG K.a₀v V U' ↔ U' ∈ MulAction.orbit (D.detGauges G) U := by
  have hRM₂ : 2 * S.L ≤ R * S.L ^ e := le_trans (by omega) hK.four_mul_L_le
  rw [← isCritical_iff_supported hRM₂ (W.supportCollar hK.two_le_R₂_mul) K.a₀v_pos.le
    hK.a₀v_le_regAvgSmallConst]
  exact h.isCritical_iff_mem_orbit hconn hK W hε₁ hV hmin hU U'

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
  h D hK hK.eM₁_le_add (DomainSeq.Support.univ D _ hK.eM₁_le_add _)

end MinimiserConstants

/-! ### The problem of a cube -/

namespace MinimiserConstants

variable {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {C : CubeSystem} {eMc : ℕ} {heMc : eMc ≤ C.mT} {j : ℕ} {hj : j ≤ C.k}
  {c : (C.s j hj).Idx}

/-- **The minimal sequence of a cube fits the numbers of the theorem** (Core,
`def:cube-minimiser`(ii) with the distance `M₁`): for `R₂ M₁ ≤ M_c` (the Core has
`M_c ≥ L R₂ M₁`, `eq:layer-condition`), the minimal sequence of `□^{∼4}` of the order `j`, with
the block size `M_c` and the separation `27`, fits `K`. -/
theorem fits_cubeSeq (hL : C.L = L) (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) :
    K.Fits (cubeSeq C eMc K.M₁ heMc j hj c) := by
  subst hL
  exact
    { L_eq := rfl
      eM₁_le := K.eM₁_le_of_mul_le hMc
      R₂_mul_le := hMc.trans (Nat.le_mul_of_pos_left _ (by norm_num))
      ten_mul_lt := K.ten_mul_lt_of_mul_le hMc heMc }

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
  exact h.minimalOrbit hK (heM₁ := hK.eM₁_le_add) (cubeSeqSupport C K.R₂_pos hMc hM₂)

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
    K.a₀v_le_regAvgSmallConst hreg hU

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
  exact WilsonLoop.exists_cubeTest_eq hO hreg
    (cubeConstraintSet_subset_avgDomainOn hr C (K.two_mul_L_le_of_mul_le hMc) K.a₀v_pos.le
      K.a₀v_le_regAvgSmallConst V)

end MinimiserConstants

end WilsonLoop

end CoreLean
