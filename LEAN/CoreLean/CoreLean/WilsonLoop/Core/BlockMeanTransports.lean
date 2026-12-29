module

public import CoreLean.WilsonLoop.Core.AverageDomain
public import CoreLean.WilsonLoop.Core.UnitAverageNearTrivial
public import CoreLean.WilsonLoop.Core.UnitGaugeFixing

/-!
# The transports of a block are means: near-trivial fields and fields with small plaquettes

The transports `𝐔(y, x)` of a block (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:group-mean`(ii)) are the means of `lem:group-mean` where the quotients `𝐔(Γ)𝐔(Γ₀)⁻¹` of the
holonomies of the paths of `𝐆(y, x)` are close to `1`: then the relative exponents
`Y_Γ = (1/i) log 𝐔(Γ)𝐔(Γ₀)⁻¹` satisfy the condition of `def:group-mean`(i), and the condition
`RelativeAverage.GoodAt` of upstream (the exponents in the open ball of radius `ϱ_m = 2^{-10}`)
holds.  This file proves it for the two kinds of field the Core meets:

* the fields with small plaquettes on the block `B¹(y)`, as in the proof of
  `lem:moved-transports`(iii): by `lem:block-holonomies`(ii) and (i) two paths of `𝐆(y, x)` differ
  by at most `6h² ≤ (3/2) L²` plaquettes, so that `‖𝐔(Γ)𝐔(Γ')⁻¹ - 1‖ ≤ √N (3/2) L² α`;
* the fields which are, after a gauge transformation unitary at `y`, the small field `e^{iA}` on
  the bonds of the block (the hypothesis `IsNearTrivialWith` of `lem:unit-average-bond`): the
  quotients are conjugate to holonomies of `e^{iA}` along closed paths of at most `8h` bonds.

On the unit lattice of a block lattice these give `Config.HasBlockMeanTransports`, the hypothesis of
`def:unit-form` on the transports of the blocks of the sites of `𝐆^{(2)}`.

## Main statements

* `CoreLean.RelativeAverage.quotG_eq_exp_expsG`: `𝐔(Γ_i) 𝐔(Γ_0)⁻¹ = e^{iY_i}`;
  `norm_quotG_sub_one_le_exp_norm_expsG_sub_one`: `‖𝐔(Γ_i) 𝐔(Γ_0)⁻¹ - 1‖ ≤ e^{‖Y_i‖} - 1`.
* `CoreLean.RelativeAverage.norm_expsG_apply_le`: `‖Y_i‖ ≤ 2 ‖𝐔(Γ_i) 𝐔(Γ_0)⁻¹ - 1‖`;
  `norm_expsG_apply_le_neg_log`, `norm_expsG_apply_le_div`: the sharp bounds `-log(1 - q)` and
  `q/(1 - q)`, `q = ‖𝐔(Γ_i) 𝐔(Γ_0)⁻¹ - 1‖`; `goodAt_of_norm_quotG_sub_one_le`: the quotients
  within `ρ < 1 - e^{-2^{-10}}` of `1` give `GoodAt` (`goodAt_of_norm_quotG_sub_one_lt`: within
  `ϱ_m/2`).
* `CoreLean.RelativeAverage.goodAt_congr_conj`, `goodAt_gauge_iff`: `GoodAt` is invariant under a
  unitary conjugation of the quotients, in particular under a gauge transformation whose value at
  the centre is unitary.
* `CoreLean.RelativeAverage.goodAt_of_forall_norm_apply_sub_one_le`: a field whose values on the
  bonds of a set containing the paths of the block lie within `e^a - 1` of `1`, with
  `e^{8ha} - 1 < ϱ_m/2`.
* `CoreLean.RelativeAverage.norm_quotG_sub_one_le_of_plaqBoundHS`: the quotients of a gauge field
  whose plaquettes in `B¹(y)` are at most `α` lie within `√N · 6h² α` of `1`;
  `goodAt_of_plaqBoundHS`: `lem:group-mean` at such fields, with `2^{12} √N L² α ≤ 1` (part of
  `lem:moved-transports`(iii)).
* `CoreLean.WilsonLoop.IsNearTrivialWith.goodAt_of_mem`: under the hypothesis of
  `lem:unit-average-bond` at a bond `c` with `‖A‖_c ≤ ρ`, `L ρ ≤ 2^{-14}`, the transports of a
  block whose paths run in the two blocks of `c` are means; `IsNearTrivialWith.goodAt_minus`,
  `IsNearTrivialWith.goodAt_plus`: the blocks of both ends of `c`;
  `goodAt_minus_of_le_unitNearRadius`, `goodAt_plus_of_le_unitNearRadius`: the radius
  `r_0²/(32 L³)` of the Core.
* `CoreLean.Config.hasBlockMeanTransports_of_plaqBoundHS`,
  `Config.hasBlockMeanTransports_of_isNearTrivialWith`: `Config.HasBlockMeanTransports`.

## Implementation notes

* **The constants.**  The Core's `lem:moved-transports`(iii) asks `α ≤ ϱ_G/(200 √N L²)` with
  `ϱ_G ≤ 1/32`, that is `α ≤ (6400 √N L²)⁻¹` at most; the condition here, `α ≤ (4096 √N L²)⁻¹`, is
  weaker.  The conclusion is the part of (iii) which says that the transports are means
  (`GoodAt`); the bound `‖X_Γ‖ ≤ ϱ_G/4` of the exponents relative to the transport, which the
  Core uses for `lem:moved-transports`(ii), is not stated here.
* **The radius of `GoodAt`.**  The logarithm series has `‖log W‖ ≤ -log(1 - ‖W - 1‖)`
  (`lem:logarithm`(i)), so that quotients within `ρ < 1 - e^{-2^{-10}}` of `1` (for instance
  `ρ ≤ 1/1025`) have exponents in the open ball of radius `ϱ_m = 2^{-10}`; the criteria below use
  the radius `ϱ_m/2 = 2^{-11}`.
* **The gauge.**  Upstream's `RelativeAverage.goodAt_gauge` asks the gauge transformation to be
  unitary at every site; `goodAt_gauge_iff`, which supersedes it, asks only the value at the
  centre `y` of the block to be unitary.  The hypothesis `IsNearTrivialWith` gives a transformation
  with values in `G` on the two blocks of the bond only.

## References

* Core, `def:group-mean`, `lem:group-mean`, `lem:block-holonomies`(i), (ii),
  `lem:moved-transports`(iii), `lem:unit-average-bond`, `def:unit-form`.
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace RelativeAverage

open LatticePaths BlockPaths BlockHolonomies RegularAverages

variable {n : ℕ} [NeZero n]

/-! ### The quotients of the holonomies -/

omit [NeZero n] in
/-- The relative exponent `Y_i = (1/i) log 𝐔(Γ_i)𝐔(Γ_0)⁻¹` is the logarithm of the quotient. -/
theorem expsG_apply (V : Config N n) (y : Site n) (h : ℕ) (x : Pts h) (i : Fin (nG h x)) :
    expsG V y h x i = (1 / Complex.I : ℂ) • LogM ((quotG V y h x i : GLN) : Mat) :=
  rfl

/-- **The quotients of a gauge transform** are conjugated by the value at the centre:
`𝐔^u(Γ_i) 𝐔^u(Γ_0)⁻¹ = u(y) 𝐔(Γ_i) 𝐔(Γ_0)⁻¹ u(y)⁻¹`, for any complex gauge transformation. -/
theorem quotG_gauge (V : Config N n) (u : Site n → GLN) (y : Site n) (h : ℕ) (x : Pts h)
    (i : Fin (nG h x)) : quotG (V.gauge u) y h x i = u y * quotG V y h x i * (u y)⁻¹ := by
  simp only [quotG, holG_gauge]
  group

/-- **The quotient is the holonomy of a closed path**: `𝐔(Γ_i) 𝐔(Γ_0)⁻¹ = 𝐔(Γ_i Γ_0⁻¹)`.  Upstream's
`RelativeAverage.quotG_eq_hol` states the existence of such a path; here it is named. -/
theorem quotG_eq_hol_append (V : Config N n) (y : Site n) (h : ℕ) (x : Pts h) (i : Fin (nG h x)) :
    quotG V y h x i = V.hol (stair y (offP h x) (ordG h x (enumG h x i)) 0 ++
      rv (stair y (offP h x) (ordG h x (firstG h x)) 0)) := by
  rw [quotG, hol_append, rv, Transports.hol_rev]
  rfl

/-- The closed path `Γ_i Γ_0⁻¹` of a quotient has at most `8h` bonds. -/
theorem length_stair_append_rv_le (y : Site n) (h : ℕ) (x : Pts h) (i : Fin (nG h x)) :
    (stair y (offP h x) (ordG h x (enumG h x i)) 0 ++
      rv (stair y (offP h x) (ordG h x (firstG h x)) 0)).length ≤ 8 * h := by
  rw [List.length_append, length_rv]
  have h1 := length_stair_le y (offP_inM h x) (ordG_perm h x (enumG h x i))
  have h2 := length_stair_le y (offP_inM h x) (ordG_perm h x (firstG h x))
  omega

/-! ### The criterion -/

omit [NeZero n] in
/-- **The relative exponents are bounded by the quotients**:
`‖Y_i‖ ≤ 2 ‖𝐔(Γ_i) 𝐔(Γ_0)⁻¹ - 1‖` where the quotient lies within `1/2` of `1`. -/
theorem norm_expsG_apply_le {V : Config N n} {y : Site n} {h : ℕ} {x : Pts h} {i : Fin (nG h x)}
    (hq : ‖((quotG V y h x i : GLN) : Mat) - 1‖ ≤ 1 / 2) :
    ‖expsG V y h x i‖ ≤ 2 * ‖((quotG V y h x i : GLN) : Mat) - 1‖ := by
  rw [expsG_apply, norm_smul, one_div, norm_inv, Complex.norm_I, _root_.inv_one, one_mul]
  exact norm_LogM_le hq

omit [NeZero n] in
/-- **The quotient is the exponential of its relative exponent**: `𝐔(Γ_i) 𝐔(Γ_0)⁻¹ = e^{iY_i}`
where the quotient lies in the domain `‖· - 1‖ < 1` of the logarithm series. -/
theorem quotG_eq_exp_expsG {V : Config N n} {y : Site n} {h : ℕ} {x : Pts h} {i : Fin (nG h x)}
    (hq : ‖((quotG V y h x i : GLN) : Mat) - 1‖ < 1) :
    ((quotG V y h x i : GLN) : Mat) = NormedSpace.exp (Complex.I • expsG V y h x i) := by
  rw [expsG_apply, smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul, exp_LogM hq]

omit [NeZero n] in
/-- **The quotients are bounded by the relative exponents**:
`‖𝐔(Γ_i) 𝐔(Γ_0)⁻¹ - 1‖ ≤ e^{‖Y_i‖} - 1` where the quotient lies in the domain `‖· - 1‖ < 1` of
the logarithm series (`quotG_eq_exp_expsG`). -/
theorem norm_quotG_sub_one_le_exp_norm_expsG_sub_one {V : Config N n} {y : Site n} {h : ℕ}
    {x : Pts h} {i : Fin (nG h x)} (hq : ‖((quotG V y h x i : GLN) : Mat) - 1‖ < 1) :
    ‖((quotG V y h x i : GLN) : Mat) - 1‖ ≤ Real.exp ‖expsG V y h x i‖ - 1 := by
  have h1 := BakerCampbellHausdorff.norm_exp_sub_one_le ℂ (Complex.I • expsG V y h x i)
  rwa [norm_smul, Complex.norm_I, one_mul, ← quotG_eq_exp_expsG hq] at h1

omit [NeZero n] in
/-- **The sharp bound of the relative exponents** (Core, `lem:logarithm`(i)):
`‖Y_i‖ ≤ -log(1 - q)` for the distance `q = ‖𝐔(Γ_i) 𝐔(Γ_0)⁻¹ - 1‖ < 1` of the quotient
from `1`. -/
theorem norm_expsG_apply_le_neg_log {V : Config N n} {y : Site n} {h : ℕ} {x : Pts h}
    {i : Fin (nG h x)} (hq : ‖((quotG V y h x i : GLN) : Mat) - 1‖ < 1) :
    ‖expsG V y h x i‖ ≤ -Real.log (1 - ‖((quotG V y h x i : GLN) : Mat) - 1‖) := by
  rw [expsG_apply, norm_smul_logM]
  exact norm_logM_le_neg_log hq

omit [NeZero n] in
/-- `‖Y_i‖ ≤ q/(1 - q)` for the distance `q = ‖𝐔(Γ_i) 𝐔(Γ_0)⁻¹ - 1‖ < 1` of the quotient
from `1`. -/
theorem norm_expsG_apply_le_div {V : Config N n} {y : Site n} {h : ℕ} {x : Pts h}
    {i : Fin (nG h x)} (hq : ‖((quotG V y h x i : GLN) : Mat) - 1‖ < 1) :
    ‖expsG V y h x i‖ ≤
      ‖((quotG V y h x i : GLN) : Mat) - 1‖ / (1 - ‖((quotG V y h x i : GLN) : Mat) - 1‖) := by
  rw [expsG_apply, norm_smul_logM]
  exact norm_logM_le_div hq

omit [NeZero n] in
/-- The relative exponents of quotients within `ρ < 1` of `1` are at most `ρ/(1 - ρ)`. -/
theorem norm_expsG_apply_le_div_of_le {V : Config N n} {y : Site n} {h : ℕ} {x : Pts h}
    {i : Fin (nG h x)} {ρ : ℝ} (hρ : ρ < 1) (hq : ‖((quotG V y h x i : GLN) : Mat) - 1‖ ≤ ρ) :
    ‖expsG V y h x i‖ ≤ ρ / (1 - ρ) :=
  (norm_expsG_apply_le_div (hq.trans_lt hρ)).trans
    (div_le_div₀ (by linarith [norm_nonneg (((quotG V y h x i : GLN) : Mat) - 1)]) hq
      (by linarith) (by linarith))

omit [NeZero n] in
/-- **Quotients near `1` give means** (Core, `def:group-mean`(i), `lem:group-mean`): if the
quotients `𝐔(Γ_i) 𝐔(Γ_0)⁻¹` of the holonomies of the paths of `𝐆(y, x)` lie within
`ρ < 1 - e^{-2^{-10}}` of `1` for every point `x` of the block, the transports from `y` are
holomorphic means (`GoodAt`): the quotients lie in the domain of the logarithm series and the
relative exponents, of norms at most `-log(1 - ρ) < 2^{-10}` (`norm_expsG_apply_le_neg_log`), in
the open ball of radius `ϱ_m = 2^{-10}`.  The threshold is sharp for this bound; it exceeds
`1/1025` (`one_div_1025_le_one_sub_exp`). -/
theorem goodAt_of_norm_quotG_sub_one_le {V : Config N n} {y : Site n} {h : ℕ} {ρ : ℝ}
    (hρ : ρ < 1 - Real.exp (-(1 / 1024))) (hq : ∀ x i, ‖((quotG V y h x i : GLN) : Mat) - 1‖ ≤ ρ) :
    GoodAt V y h := by
  have he := Real.exp_pos (-(1 / 1024))
  refine ⟨fun x i ↦ (hq x i).trans_lt (by linarith), fun x ↦ (pi_norm_lt_iff (by norm_num)).2 ?_⟩
  intro i
  have h1 : Real.exp (-(1 / 1024)) < 1 - ‖((quotG V y h x i : GLN) : Mat) - 1‖ := by
    linarith [hq x i]
  have hlog := (Real.lt_log_iff_exp_lt (by linarith)).2 h1
  exact (norm_expsG_apply_le_neg_log (by linarith)).trans_lt (by linarith)

/-- `1/1025 ≤ 1 - e^{-2^{-10}}`, from `e^{2^{-10}} ≥ 1 + 2^{-10}`. -/
theorem one_div_1025_le_one_sub_exp : (1 : ℝ) / 1025 ≤ 1 - Real.exp (-(1 / 1024)) := by
  have h := Real.add_one_le_exp (1 / 1024)
  have e : Real.exp (-(1 / 1024)) * Real.exp (1 / 1024) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos (-(1 / 1024))]

omit [NeZero n] in
/-- Quotients within `ϱ_m/2 = 2^{-11}` of `1` give `GoodAt`: `goodAt_of_norm_quotG_sub_one_le`. -/
theorem goodAt_of_norm_quotG_sub_one_lt {V : Config N n} {y : Site n} {h : ℕ}
    (hq : ∀ x i, ‖((quotG V y h x i : GLN) : Mat) - 1‖ < 1 / 2048) : GoodAt V y h :=
  goodAt_of_norm_quotG_sub_one_le (lt_of_lt_of_le (by norm_num) one_div_1025_le_one_sub_exp)
    fun x i ↦ (hq x i).le

omit [NeZero n] in
/-- **`GoodAt` is invariant under a unitary conjugation of the quotients**: if the quotients of
`𝐔'` at `y` are those of `𝐔` conjugated by a unitary `W`, then so are the relative exponents, and
`𝐔'` satisfies `GoodAt` at `y` iff `𝐔` does. -/
theorem goodAt_congr_conj {V V' : Config N n} {y : Site n} {h : ℕ} {W : GLN}
    (hW : ((W : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (hVV : ∀ x i, quotG V' y h x i = W * quotG V y h x i * W⁻¹) :
    GoodAt V' y h ↔ GoodAt V y h := by
  have hq (x : Pts h) (i : Fin (nG h x)) :
      ‖((quotG V' y h x i : GLN) : Mat) - 1‖ = ‖((quotG V y h x i : GLN) : Mat) - 1‖ := by
    rw [hVV, norm_Ad_sub_one hW]
  have hY (x : Pts h) (i : Fin (nG h x)) : ‖expsG V' y h x i‖ = ‖expsG V y h x i‖ := by
    have e : ((W * quotG V y h x i * W⁻¹ : GLN) : Mat) = Ad W ((quotG V y h x i : GLN) : Mat) := by
      simp only [Ad, Units.val_mul]
    rw [expsG_apply, expsG_apply, hVV, e, CoreLean.LogM_Ad, ← Ad_smul,
      SupportCont.opNorm_Ad_unitary hW]
  have he (x : Pts h) : ‖expsG V' y h x‖ = ‖expsG V y h x‖ := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_)
    · exact (hY x i).trans_le (norm_le_pi_norm _ i)
    · exact (hY x i).symm.trans_le (norm_le_pi_norm _ i)
  simp only [GoodAt, hq, he]

/-- **`GoodAt` is gauge invariant** under a complex gauge transformation `u` whose value at the
centre `y` is unitary: the quotients of `𝐔^u` are those of `𝐔` conjugated by `u(y)`
(`quotG_gauge`).  This supersedes upstream's `RelativeAverage.goodAt_gauge`, which asks `u` to be
unitary at every site. -/
theorem goodAt_gauge_iff {V : Config N n} {u : Site n → GLN} {y : Site n} {h : ℕ}
    (hu : ((u y : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ) :
    GoodAt (V.gauge u) y h ↔ GoodAt V y h :=
  goodAt_congr_conj hu (quotG_gauge V u y h)

/-- **A field near `1` on the paths of a block has means as transports**: if the values of `𝐔` on
the bonds with both ends in a set `S` which contains the paths of `𝐆(y, x)` for every `x`, and
their inverses, lie within `e^a - 1` of `1`, `a ≥ 0`, and `e^{8ha} - 1 < 2^{-11}`, the transports
from `y` are holomorphic means: the quotients are holonomies along closed paths of at most `8h`
bonds of `S` (`Config.norm_hol_sub_one_le_exp`). -/
theorem goodAt_of_forall_norm_apply_sub_one_le {U : Config N n} {S : Site n → Prop} {y : Site n}
    {h : ℕ} {a : ℝ} (hS : ∀ x Γ, ∀ t ∈ stair y (offP h x) (ordG h x Γ) 0, S t.site ∧ S t.plus)
    (hU : ∀ σ w, S w → S (w + unit n σ) → ‖((U σ w : GLN) : Mat) - 1‖ ≤ Real.exp a - 1 ∧
      ‖(((U σ w)⁻¹ : GLN) : Mat) - 1‖ ≤ Real.exp a - 1)
    (ha₀ : 0 ≤ a) (ha : Real.exp (8 * h * a) - 1 < 1 / 2048) : GoodAt U y h := by
  refine goodAt_of_norm_quotG_sub_one_lt fun x i ↦ ?_
  rw [quotG_eq_hol_append]
  refine ((Config.norm_hol_sub_one_le_exp hU fun t ht ↦ ?_).trans
    (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)).trans_lt ha
  · rcases List.mem_append.1 ht with ht | ht
    · exact hS x _ t ht
    · simp only [rv, List.mem_reverse, List.mem_map] at ht
      obtain ⟨t', ht', rfl⟩ := ht
      rw [Bond.rev_site, Bond.rev_plus]
      exact (hS x _ t' ht').symm
  · have := length_stair_append_rv_le y h x i
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) ha₀

/-- **The quotients of a gauge field with small plaquettes on a block** (Core, the proof of
`lem:moved-transports`(iii), from `lem:block-holonomies`(ii) and (i)): if the plaquettes of a gauge
field with corners in the block `B¹(y)` of half-width `h` are at most `α ≥ 0` in the
Hilbert–Schmidt norm, then `‖U(Γ_i) U(Γ_0)⁻¹ - 1‖ ≤ √N · 6h² α`: two paths of `𝐆(y, x)` differ by
at most `6h²` moves across plaquettes of `B¹(y)`
(`BlockHolonomies.block_holonomies_ii_paths`, `BlockHolonomies.block_holonomies_i`). -/
theorem norm_quotG_sub_one_le_of_plaqBoundHS {U : Config N n} (hU : U.IsGaugeField) {y : Site n}
    {h : ℕ} {α : ℝ} (hP : PlaqBoundHS U (RegB y h) α) (hα : 0 ≤ α) (x : Pts h)
    (i : Fin (nG h x)) :
    ‖((quotG U y h x i : GLN) : Mat) - 1‖ ≤ Real.sqrt N * (6 * h ^ 2 * α) := by
  obtain ⟨-, ⟨k, hk, hred⟩, -⟩ := block_holonomies_ii_paths y hP x (enumG h x i) (firstG h x)
  rw [quotG_eq_hol_append]
  refine (block_holonomies_i hU hred).2.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hα

/-- **`lem:group-mean` at fields with small plaquettes** (part of `lem:moved-transports`(iii); the
bound `‖X_Γ‖ ≤ ϱ_G/4` of the exponents relative to the transport is not stated): if the plaquettes
of a gauge field `U` with corners in the block `B¹(y)` of half-width `h` are at most `α` in the
Hilbert–Schmidt norm, and `2^{12} √N (2h + 1)² α ≤ 1`, the transports from `y` are holomorphic
means: `‖U(Γ_i) U(Γ_0)⁻¹ - 1‖ ≤ √N · 6h² α ≤ (3/2) √N L² α < 2^{-11}`
(`norm_quotG_sub_one_le_of_plaqBoundHS`).  The Core asks `α ≤ ϱ_G/(200 √N L²)`, which implies the
condition here (`ϱ_G ≤ 1/32`). -/
theorem goodAt_of_plaqBoundHS {U : Config N n} (hU : U.IsGaugeField) {y : Site n} {h : ℕ}
    {α : ℝ} (hP : PlaqBoundHS U (RegB y h) α)
    (hα : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * α ≤ 1) : GoodAt U y h := by
  refine goodAt_of_norm_quotG_sub_one_lt fun x i ↦ ?_
  have hN := Real.sqrt_nonneg (N : ℝ)
  have hα' : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * max α 0 ≤ 1 := by
    rcases le_total α 0 with h0 | h0
    · rw [max_eq_right h0, mul_zero]
      exact zero_le_one
    · rwa [max_eq_left h0]
  have hq := norm_quotG_sub_one_le_of_plaqBoundHS hU (hP.mono subset_rfl (le_max_left α 0))
    (le_max_right α 0) x i
  have h2 : 6 * (h : ℝ) ^ 2 * max α 0 ≤ 3 / 2 * (2 * h + 1) ^ 2 * max α 0 := by
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * h + 3 / 2) (le_max_right α 0)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hN]

end RelativeAverage

/-! ### The unit lattice of a block lattice -/

namespace WilsonLoop

open RelativeAverage LatticePaths BlockPaths BlockHolonomies

variable {m L : ℕ} [NeZero (L * m)] {G : GaugeGroup N} {V : Config N (L * m)}
  {c : Fin 4 × Site m} {ρ r : ℝ} {u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A : Form1 N (L * m)}

/-- The arithmetic of `IsNearTrivialWith.goodAt_of_mem`: `e^{8 ⌊L/2⌋ ρ} - 1 < 2^{-11}` for
`0 ≤ L ρ ≤ 2^{-14}`, from `e^t - 1 ≤ t + t²` (`Real.abs_exp_sub_one_le` gives only `≤ 2t`, not
the strict bound at `t = 2^{-12}`). -/
private theorem exp_mul_sub_one_lt (hρ₀ : 0 ≤ ρ) (hρ : (L : ℝ) * ρ ≤ 1 / 16384) :
    Real.exp (8 * ((L / 2 : ℕ) : ℝ) * ρ) - 1 < 1 / 2048 := by
  have hh : (8 * ((L / 2 : ℕ) : ℝ)) ≤ 4 * L := by
    have : 2 * (L / 2) ≤ L := Nat.mul_div_le L 2
    have : (2 * ((L / 2 : ℕ) : ℝ)) ≤ L := by exact_mod_cast this
    linarith
  have ht₀ : 0 ≤ 8 * ((L / 2 : ℕ) : ℝ) * ρ := by positivity
  have ht : 8 * ((L / 2 : ℕ) : ℝ) * ρ ≤ 1 / 4096 :=
    (mul_le_mul_of_nonneg_right hh hρ₀).trans (by linarith)
  have h := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 8 * ((L / 2 : ℕ) : ℝ) * ρ)
    (by rw [abs_le]; constructor <;> linarith))).2
  nlinarith

/-- The values of `V^u`, and their inverses, on the bonds of the two blocks of `c` lie within
`e^{‖A‖_c} - 1` of `1`, under the hypothesis of `lem:unit-average-bond`. -/
theorem IsNearTrivialWith.norm_gauge_apply_sub_one_le (hV : IsNearTrivialWith L G V c ρ u A)
    (σ : Fin 4) (w : Site (L * m)) (hw : blockPair L c.1 c.2 w)
    (hw' : blockPair L c.1 c.2 (w + unit _ σ)) :
    ‖((V.gauge u σ w : GLN) : Mat) - 1‖ ≤ Real.exp (blockNorm L c A) - 1 ∧
      ‖(((V.gauge u σ w)⁻¹ : GLN) : Mat) - 1‖ ≤ Real.exp (blockNorm L c A) - 1 := by
  have h := norm_moveC_gauge_apply_sub_one_le (B := 0) hV.mem hV.gauge_eq σ w hw hw'
  rwa [AdF_zero, AverageHolo.moveC_zero, map_zero, zero_add] at h

/-- **The transports of a block inside the two blocks of `c` are means under the hypothesis of
`lem:unit-average-bond`** (Core, `lem:group-mean` with the hypothesis of `lem:unit-average-bond`):
if `V^u = e^{iA}` on the bonds of the two blocks of `c`, with `u` in `G` there, `‖A‖_c ≤ ρ` and
`L ρ ≤ 2^{-14}`, then the transports of `V` from every site `z` of the two blocks whose block paths
`𝐆(z, x)` run in the two blocks are holomorphic means. -/
theorem IsNearTrivialWith.goodAt_of_mem (hV : IsNearTrivialWith L G V c ρ u A)
    (hρ : (L : ℝ) * ρ ≤ 1 / 16384) {z : Site (L * m)} (hz : blockPair L c.1 c.2 z)
    (hpaths : ∀ x Γ, ∀ t ∈ stair z (offP (L / 2) x) (ordG (L / 2) x Γ) 0,
      blockPair L c.1 c.2 t.site ∧ blockPair L c.1 c.2 t.plus) :
    GoodAt V z (L / 2) := by
  have hρ₀ : 0 ≤ ρ := (blockNorm_nonneg c A).trans hV.blockNorm_le
  rw [← goodAt_gauge_iff (u := u) (G.unitary _ (hV.mem _ hz))]
  refine goodAt_of_forall_norm_apply_sub_one_le hpaths hV.norm_gauge_apply_sub_one_le
    (blockNorm_nonneg c A) ?_
  refine lt_of_le_of_lt (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1) (exp_mul_sub_one_lt hρ₀ hρ)
  exact mul_le_mul_of_nonneg_left hV.blockNorm_le (by positivity)

/-- **The transports of the block of `c_-` are means under the hypothesis of
`lem:unit-average-bond`**, with `‖A‖_c ≤ ρ` and `L ρ ≤ 2^{-14}`, for odd `L` and a block lattice
with two points per side. -/
theorem IsNearTrivialWith.goodAt_minus (hV : IsNearTrivialWith L G V c ρ u A) (hL : Odd L)
    (hm : 2 ≤ m) (hρ : (L : ℝ) * ρ ≤ 1 / 16384) : GoodAt V (scaleSite L c.2) (L / 2) :=
  hV.goodAt_of_mem hρ (blockPair_scaleSite hL hm c.1 c.2)
    fun x Γ ↦ (blockPair_of_mem_blockPaths hL hm c.1 c.2 x).1 Γ

/-- **The transports of the block of `c_+ = L (c₋ + e_μ)` are means under the hypothesis of
`lem:unit-average-bond`**, with `‖A‖_c ≤ ρ` and `L ρ ≤ 2^{-14}`, for odd `L` and a block lattice
with two points per side. -/
theorem IsNearTrivialWith.goodAt_plus (hV : IsNearTrivialWith L G V c ρ u A) (hL : Odd L)
    (hm : 2 ≤ m) (hρ : (L : ℝ) * ρ ≤ 1 / 16384) :
    GoodAt V (ofs (scaleSite L c.2) (Pi.single c.1 (L : ℤ))) (L / 2) :=
  hV.goodAt_of_mem hρ (blockPair_ofs_single hL hm c.1 c.2)
    fun x Γ ↦ (blockPair_of_mem_blockPaths hL hm c.1 c.2 x).2.2.1 Γ

/-- **The radius of the Core**: `IsNearTrivialWith.goodAt_minus` for the radius
`ρ ≤ r_0²/(32 L³)` of the hypothesis of `lem:unit-average-bond`, `r_G > 0`. -/
theorem IsNearTrivialWith.goodAt_minus_of_le_unitNearRadius
    (hV : IsNearTrivialWith L G V c ρ u A) (hr : 0 < r) (hL : Odd L) (hm : 2 ≤ m)
    (hρ : ρ ≤ unitNearRadius r L) : GoodAt V (scaleSite L c.2) (L / 2) :=
  hV.goodAt_minus hL hm ((mul_le_mul_of_nonneg_left hρ (Nat.cast_nonneg L)).trans
    (natCast_mul_unitNearRadius_le hr hL.pos))

/-- **The radius of the Core**: `IsNearTrivialWith.goodAt_plus` for the radius
`ρ ≤ r_0²/(32 L³)` of the hypothesis of `lem:unit-average-bond`, `r_G > 0`. -/
theorem IsNearTrivialWith.goodAt_plus_of_le_unitNearRadius
    (hV : IsNearTrivialWith L G V c ρ u A) (hr : 0 < r) (hL : Odd L) (hm : 2 ≤ m)
    (hρ : ρ ≤ unitNearRadius r L) :
    GoodAt V (ofs (scaleSite L c.2) (Pi.single c.1 (L : ℤ))) (L / 2) :=
  hV.goodAt_plus hL hm ((mul_le_mul_of_nonneg_left hρ (Nat.cast_nonneg L)).trans
    (natCast_mul_unitNearRadius_le hr hL.pos))

end WilsonLoop

namespace Config

open RelativeAverage WilsonLoop LatticePaths BlockHolonomies

variable {m L : ℕ} [NeZero (L * m)] {G : GaugeGroup N} {V : Config N (L * m)}

/-- **The transports of the blocks of a gauge field with small plaquettes are means** (Core,
`lem:moved-transports`(iii) and `lem:group-mean`; the hypothesis of `def:unit-form` on the
transports at the blocks of `Γ_{n+1}`): for an odd `L`, if the plaquettes of a gauge field of the
unit lattice with corners in the block `B¹(y)` of every `y ∈ ys` are at most `α`, with
`2^{12} √N L² α ≤ 1`, the transports of the blocks of `ys` are means. -/
theorem hasBlockMeanTransports_of_plaqBoundHS (hV : V.IsGaugeField) (hL : Odd L)
    {ys : Finset (Site m)} {α : ℝ}
    (hP : ∀ y ∈ ys, PlaqBoundHS V (RegB (scaleSite L y) (L / 2)) α)
    (hα : 4096 * Real.sqrt N * (L : ℝ) ^ 2 * α ≤ 1) : V.HasBlockMeanTransports L ys := by
  intro y hy
  refine goodAt_of_plaqBoundHS hV (hP y hy) ?_
  rwa [Nat.two_mul_cast_div_two_add_one_of_odd hL]

/-- **The transports of the blocks of a field near a gauge transform of the trivial field are
means** (Core, `lem:group-mean` under the hypothesis of `lem:unit-average-bond`): for an odd `L`
and a block lattice with two points per side, if every `y ∈ ys` is the first end of a bond `c` at
which `V` satisfies the hypothesis of `lem:unit-average-bond` with `L ρ ≤ 2^{-14}`, the transports
of the blocks of `ys` are means. -/
theorem hasBlockMeanTransports_of_isNearTrivialWith (hL : Odd L) (hm : 2 ≤ m)
    {ys : Finset (Site m)} {ρ : ℝ} (hρ : (L : ℝ) * ρ ≤ 1 / 16384)
    (hV : ∀ y ∈ ys, ∃ (μ : Fin 4) (u : Site (L * m) → GLN) (A : Form1 N (L * m)),
      IsNearTrivialWith L G V (μ, y) ρ u A) :
    V.HasBlockMeanTransports L ys := by
  intro y hy
  obtain ⟨μ, u, A, h⟩ := hV y hy
  exact h.goodAt_minus hL hm hρ

end Config

end CoreLean
