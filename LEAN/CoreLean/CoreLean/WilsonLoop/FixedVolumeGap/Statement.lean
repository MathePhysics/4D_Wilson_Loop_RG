module

public import CoreLean.WilsonLoop.FixedVolumeGap.Limit
public import CoreLean.WilsonLoop.FixedVolumeGap.Magnetic
public import CoreLean.WilsonLoop.FixedVolumeGap.Spectrum
public import CoreLean.WilsonLoop.RGConstruction

/-!
# The mass gap at fixed spatial volume: the statement, and its functional-analytic assembly

The conclusion of [FV] `thm:main` (upstream's `drafts/FINITE_VOLUME_MASS_GAP.tex`, fv:56–66) for
a sequence of couplings `β_K` at fixed spatial period `R = 2 u L^{m_T}` (`FixedVolumeGapAt`), and
for the bare couplings of an RG construction at every coupling `ḡ ∈ (0, γ₀]` and every `m_T`
(`FixedVolumeGap`):

1. the lists `(b_{i,K})_i` of [FV] `eq:normalisation` converge in `ℓ¹`;
2. each ordered energy `E_{i,K}` converges to a finite limit `E_i`, and `E_0 ≤ E_1 ≤ ⋯`;
3. the Hamiltonian `H_R e_i = E_i e_i` has trace-class heat operators at all positive times;
4. `0` is a simple eigenvalue of `H_R`, and `0 < m_R = E_1 = lim_K E_{1,K} < ∞`;
5. the correlation bound `|ω(A* e^{-tH_R} B) - conj ω(A) ω(B)| ≤ e^{-m_R t} ‖(1-P)AΩ‖ ‖(1-P)BΩ‖`
   for all bounded operators `A`, `B` and `t ≥ 0`;
6. the magnetic clause: on each common extraction of the magnetic projections every spatial class
   survives and has a simple lowest state, and only the zero class attains energy zero
   (`MagneticSectorsAt`, with the universal cover `G̃` and the flux labels of [FV] §4).

Clauses 1–5 are `FixedVolumeGapAt`, clause 6 is `MagneticSectorsAt`; `RGConstruction.FixedVolumeGap`
asserts both.

The proof of [FV] reaches the statement through four results about the cutoff theory (the inputs
of `FixedVolumeGapAt.of_inputs`): the heat-trace bound `lem:trace` (`HeatTraceBounded`), the
`ℓ¹` convergence `prop:cutoff` (`SingularValuesConvergeL1`), the finiteness of all limiting
levels (`prop:squares`), and the strict gap of the vacuum (`sec:strict`, `eq:T13`).  The rest is
functional analysis, done here.

The correlation bound (5) follows, in this representation, from `E_0 = 0`, the order of the
levels and `0 < E_1` (`IsGappedLimit.mk'`); it is kept as a clause because [FV] states it.

## Main definitions

* `CoreLean.WilsonLoop.FixedVolumeGapAt G L mT u β`: the conclusion of [FV] `thm:main` without the
  magnetic clause, which is `CoreLean.WilsonLoop.MagneticSectorsAt G L mT u β`.
* `CoreLean.WilsonLoop.RGConstruction.AtTunings rg P`: `P` at every tuning `ḡ ∈ (0, γ₀]`, `m_T`
  of `rg`.
* `CoreLean.WilsonLoop.RGConstruction.FixedVolumeGap rg`: the same for the bare couplings of `rg`.
* `CoreLean.WilsonLoop.HeatTraceBounded`, `CoreLean.WilsonLoop.SingularValuesConvergeL1`: the
  conclusions of [FV] `lem:trace` and `prop:cutoff`.

## Main statements

* `CoreLean.WilsonLoop.FixedVolumeGapAt.of_inputs`: the assembly of [FV] (after `lem:trace`,
  fv:101–108, and the end of `sec:strict`, fv:845–849).
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped NNReal ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} (G : GaugeGroup N) [CompactSpace G.carrier] (L mT : ℕ) [NeZero L]

/-- **The mass gap at fixed spatial volume**, [FV] `thm:main` (fv:56–66) at the spatial period
`R = 2 u L^{m_T}` for the couplings `β_K = β K`, without its magnetic clause
(`MagneticSectorsAt`): the lists `b_{·,K}` of `eq:normalisation` converge in `ℓ¹`, and the cutoff
energies `E_{i,K}` converge to the energies of a diagonal Hamiltonian `H_R e_i = E_i e_i` on
`ℓ²(ℕ)` with the spectral clauses of `IsGappedLimit`: finite ordered levels, trace class heat
operators at all `t > 0`, a simple eigenvalue `0`, `0 < m_R = E_1`, and the correlation bound for
all bounded operators `A`, `B` and `t ≥ 0`, with the vacuum `Ω = e_0`.

[FV] states the correlation bound for "bounded interval operators"; it is stated here for all
bounded operators on the limiting space, which is more general.  In this representation it is a
consequence of the other spectral clauses (`IsGappedLimit.mk'`), as in [FV] fv:845–847. -/
structure FixedVolumeGapAt (u : ℝ) (β : ℕ → ℝ) : Prop where
  /-- The lists `(b_{i,K})_i` converge in `ℓ¹` ([FV] `thm:main`, first sentence). -/
  exists_tendstoL1 : ∃ b : ℕ → ℝ≥0, TendstoL1 (periodSingularValues G L mT β) atTop b
  /-- The limiting energies, with the clauses on `H_R` ([FV] `thm:main`). -/
  exists_isGappedLimit : ∃ E : ℕ → ℝ≥0, IsGappedLimit (cutoffEnergies G L mT u β) E

variable {G L} in
/-- The couplings `β_K = g₀(K, ḡ)⁻²` of the bare couplings of an RG construction at `ḡ` ([FV]
fv:40–42: the same bare coupling on every torus of cutoff `K`).  It would sit next to
`RGConstruction.bareCoupling`, but `RGConstruction.lean` is imported by upstream's modules, and
an edit there rebuilds them all. -/
abbrev RGConstruction.bareBeta (rg : RGConstruction G L) (gbar : ℝ) : ℕ → ℝ :=
  fun K ↦ rg.bareCoupling gbar K ^ (-2 : ℤ)

omit [CompactSpace G.carrier] [NeZero L] in
variable {G L} in
/-- The couplings `β_K = g₀(K, ḡ)⁻²` are nonnegative. -/
theorem RGConstruction.bareBeta_nonneg (rg : RGConstruction G L) (gbar : ℝ) (K : ℕ) :
    0 ≤ rg.bareBeta gbar K :=
  Even.zpow_nonneg (by decide) _

/-! ### The tunings of an RG construction -/

section AtTunings

omit [CompactSpace G.carrier] [NeZero L]

variable {G L} {rg : RGConstruction G L} {P Q : ℕ → (ℕ → ℝ) → Prop}

variable (rg) in
/-- **A property at every tuning of an RG construction at fixed spatial volume** ([FV]
`thm:main`, "for the tuning of [W] and fixed `R`"): `P m_T β` holds for the couplings
`β_K = g₀(K, ḡ)⁻²` of the bare couplings of `rg` at every coupling `ḡ ∈ (0, γ₀]` (the range of
[WL]) and every `m_T`, which fixes the spatial period `R = 2 u L^{m_T}` up to the unit `u`. -/
def RGConstruction.AtTunings (P : ℕ → (ℕ → ℝ) → Prop) : Prop :=
  ∀ gbar : ℝ, 0 < gbar → gbar ≤ rg.constants.γ₀ → ∀ mT : ℕ, P mT (rg.bareBeta gbar)

/-- Modus ponens at every tuning. -/
theorem RGConstruction.AtTunings.mp (h : rg.AtTunings P)
    (hPQ : rg.AtTunings fun mT β ↦ P mT β → Q mT β) : rg.AtTunings Q :=
  fun gbar hg hg' mT ↦ hPQ gbar hg hg' mT (h gbar hg hg' mT)

/-- A property at every tuning gives its consequences at every tuning. -/
theorem RGConstruction.AtTunings.mono (h : rg.AtTunings P) (hPQ : ∀ mT β, P mT β → Q mT β) :
    rg.AtTunings Q :=
  fun gbar hg hg' mT ↦ hPQ _ _ (h gbar hg hg' mT)

/-- Two properties at every tuning give their conjunction. -/
theorem RGConstruction.AtTunings.and (hP : rg.AtTunings P) (hQ : rg.AtTunings Q) :
    rg.AtTunings fun mT β ↦ P mT β ∧ Q mT β :=
  fun gbar hg hg' mT ↦ ⟨hP gbar hg hg' mT, hQ gbar hg hg' mT⟩

variable (rg) in
/-- The couplings of the tunings are nonnegative. -/
theorem RGConstruction.atTunings_nonneg : rg.AtTunings fun _ β ↦ ∀ K, 0 ≤ β K :=
  fun gbar _ _ _ ↦ rg.bareBeta_nonneg gbar

end AtTunings

variable {G L} in
/-- **The mass gap at fixed spatial volume for the tuning of an RG construction** ([FV]
`thm:main`, "for the tuning of [W] and fixed `R`"): for every coupling `ḡ ∈ (0, γ₀]`, every
`m_T` and every length `u > 0`, `FixedVolumeGapAt` and its magnetic clause `MagneticSectorsAt`
hold for the couplings `β_K = g₀(K, ḡ)⁻²` of the bare couplings of `rg` ([FV] fv:40–42: the same
bare coupling on every torus). -/
def RGConstruction.FixedVolumeGap (rg : RGConstruction G L) : Prop :=
  rg.AtTunings fun mT β ↦ ∀ u : ℝ, 0 < u →
    FixedVolumeGapAt G L mT u β ∧ MagneticSectorsAt G L mT u β

/-! ### The inputs from the cutoff theory -/

/-- **The heat-trace bound**, the conclusion of [FV] `lem:trace` (fv:87–99): for every `t > 0`
there is a finite `C_R(t)` with `F_K(t) ≤ C_R(t)` for all sufficiently large `K`. -/
def HeatTraceBounded (u : ℝ) (β : ℕ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ C : ℝ≥0, ∀ᶠ K in atTop, heatTrace G L mT u β K t ≤ C

/-- **The `ℓ¹` convergence of the singular values**, the conclusion of [FV] `prop:cutoff`
(fv:114–151): the lists `b_{·,K}` converge in `ℓ¹` along the full sequence of cutoffs, to the
limiting singular values `b_i = lim_K b_{i,K}` (`singularValuesConvergeL1_iff`: to some list). -/
def SingularValuesConvergeL1 (β : ℕ → ℝ) : Prop :=
  TendstoL1 (periodSingularValues G L mT β) atTop (limitSingularValues G L mT β)

variable {G L mT} in
/-- The `ℓ¹` convergence to the limiting singular values is the `ℓ¹` convergence to some list. -/
theorem singularValuesConvergeL1_iff {β : ℕ → ℝ} :
    SingularValuesConvergeL1 G L mT β ↔
      ∃ b : ℕ → ℝ≥0, TendstoL1 (periodSingularValues G L mT β) atTop b := by
  refine ⟨fun h ↦ ⟨_, h⟩, fun ⟨b, h⟩ ↦ ?_⟩
  change TendstoL1 _ atTop fun i ↦ limUnder atTop fun K ↦ periodSingularValues G L mT β K i
  rwa [h.limUnder_eq]

/-! ### Functional-analytic leaves -/

/-- **The normalisation `∑_i b_{i,K}² = 1`** ([FV] fv:53).  For the positive operator `T_K`
(`transfer_isPositive`), `b_{i,K}² = s_i(T_K)^{2N} / Z_K(C_R)` with `2N = R / h_K`, and
`∑_i s_i(T_K)^{2N} = Tr T_K^{R/h_K} = Z_K(C_R)` (`traceNorm_transfer_pow`, the four-dimensional
lattice of time side `2 L^{m_T + K}` being the cube `C_R`).  Lattice and functional analysis. -/
theorem tsum_sq_periodSingularValues {β : ℕ → ℝ} {K : ℕ} (hβ : 0 ≤ β K) :
    ∑' i, ((periodSingularValues G L mT β K i : ℝ≥0∞)) ^ 2 = 1 := by
  have _ := @transfer_isPositive
  have _ := @isCompactOperator_transfer
  have _ := @traceNorm_transfer_pow
  -- the four-dimensional lattice of `traceNorm_transfer_pow` is the cube `C_R` of [WL]
  have _ := @torusPartitionFn_const
  sorry

/-- **The limiting singular values have summable powers** ([FV] after `lem:trace`, fv:101–104):
`∑_i b_{i,K}^η = F_K(ηR/2) / F_K(R)^{η/2} ≤ C_R(ηR/2)` for `η > 0`, uniformly for late `K` (by
`tsum_sq_periodSingularValues` and `F_K ≥ 1`), and Fatou's lemma passes the bound to the limit.
Functional analysis, given `lem:trace` and `prop:cutoff`. -/
theorem summable_rpow_limitSingularValues {u : ℝ} (hu : 0 < u) {β : ℕ → ℝ}
    (hβ : ∀ K, 0 ≤ β K) (htr : HeatTraceBounded G L mT u β)
    (hcut : SingularValuesConvergeL1 G L mT β) {η : ℝ} (hη : 0 < η) :
    Summable fun i ↦ (limitSingularValues G L mT β i : ℝ) ^ η := by
  have _ := @tsum_sq_periodSingularValues
  sorry

/-! ### The assembly -/

variable {G L mT}

/-- Under `prop:cutoff`, each `b_{i,K}` tends to the limiting singular value `b_i`. -/
theorem SingularValuesConvergeL1.tendsto {β : ℕ → ℝ} (hcut : SingularValuesConvergeL1 G L mT β)
    (i : ℕ) :
    Tendsto (fun K ↦ periodSingularValues G L mT β K i) atTop
      (𝓝 (limitSingularValues G L mT β i)) :=
  TendstoL1.tendsto_apply hcut i

/-- The limiting singular values are nonincreasing. -/
theorem SingularValuesConvergeL1.antitone {β : ℕ → ℝ} (hcut : SingularValuesConvergeL1 G L mT β) :
    Antitone (limitSingularValues G L mT β) := fun _ _ hij ↦
  le_of_tendsto_of_tendsto' (hcut.tendsto _) (hcut.tendsto _) fun K ↦
    (halfPeriodTransfer G L mT β K).antitone_singularValues hij

/-- **The assembly of [FV] `thm:main`** from the four results on the cutoff theory: the heat-trace
bound (`lem:trace`), the `ℓ¹` convergence (`prop:cutoff`), the positivity of all the limiting
singular values, that is the finiteness of all the limiting levels (`prop:squares`, fv:180), and
the strict inequality `b_1 < b_0`, that is the simple vacuum and `m_R > 0` (`sec:strict`,
`eq:T13`).  The limiting energies are `E_i = (2/R) log (b_0 / b_i)`; the heat operators are trace
class by `summable_rpow_limitSingularValues` (fv:101–108); the correlation bound is
`correlationBound_diagonalHeat` (fv:845–847), through `IsGappedLimit.mk'`. -/
theorem FixedVolumeGapAt.of_inputs {u : ℝ} (hu : 0 < u) {β : ℕ → ℝ} (hβ : ∀ K, 0 ≤ β K)
    (htr : HeatTraceBounded G L mT u β) (hcut : SingularValuesConvergeL1 G L mT β)
    (hpos : ∀ i, 0 < limitSingularValues G L mT β i)
    (hgap : limitSingularValues G L mT β 1 < limitSingularValues G L mT β 0) :
    FixedVolumeGapAt G L mT u β := by
  set b := limitSingularValues G L mT β with hb
  set τ : ℝ := u * L ^ mT with hτdef
  have hτ : 0 < τ := mul_pos hu (pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))) _)
  have hanti := hcut.antitone
  have hpos' : ∀ i, (0 : ℝ) < b i := fun i ↦ hpos i
  have hlog : ∀ i, 0 ≤ τ⁻¹ * Real.log (b 0 / b i : ℝ≥0) := fun i ↦ by
    refine mul_nonneg (inv_nonneg.2 hτ.le) (Real.log_nonneg ?_)
    rw [NNReal.coe_div, le_div_iff₀ (hpos' i), one_mul]
    exact_mod_cast hanti (Nat.zero_le i)
  set E : ℕ → ℝ≥0 := fun i ↦ (τ⁻¹ * Real.log (b 0 / b i : ℝ≥0)).toNNReal with hEdef
  have hE : ∀ i, (E i : ℝ) = τ⁻¹ * Real.log (b 0 / b i : ℝ≥0) := fun i ↦
    Real.coe_toNNReal _ (hlog i)
  have hE0 : E 0 = 0 := by
    ext
    rw [hE, div_self (hpos 0).ne', NNReal.coe_one, Real.log_one, mul_zero, NNReal.coe_zero]
  have hEpos : ∀ i, i ≠ 0 → 0 < E i := fun i hi ↦ by
    rw [← NNReal.coe_pos, hE]
    refine mul_pos (inv_pos.2 hτ) (Real.log_pos ?_)
    rw [NNReal.coe_div, one_lt_div (hpos' i)]
    exact_mod_cast (hanti (Nat.one_le_iff_ne_zero.2 hi)).trans_lt hgap
  have hmono : Monotone E := fun i j hij ↦ by
    rw [← NNReal.coe_le_coe, hE, hE]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (inv_nonneg.2 hτ.le)
    · simp only [NNReal.coe_div]
      exact div_pos (hpos' 0) (hpos' i)
    · simp only [NNReal.coe_div]
      exact div_le_div_of_nonneg_left (hpos' 0).le (hpos' j) (by exact_mod_cast hanti hij)
  refine ⟨⟨b, hcut⟩, E, IsGappedLimit.mk' (fun i ↦ ?_) hmono (fun t ht ↦ ?_)
    fun i ↦ ⟨fun h ↦ by_contra fun hi ↦ (hEpos i hi).ne' h, fun h ↦ h ▸ hE0⟩⟩
  · -- the energies converge
    have hev : ∀ᶠ K in atTop, cutoffEnergies G L mT u β K i =
        ((τ⁻¹ * Real.log (periodSingularValues G L mT β K 0 / periodSingularValues G L mT β K i :
          ℝ≥0) : ℝ) : EReal) := by
      filter_upwards [(hcut.tendsto i).eventually (eventually_gt_nhds (hpos i))] with K hK
      exact energyLevels_of_ne_zero hK.ne'
    refine (tendsto_congr' hev).2 (EReal.tendsto_coe.2 ?_)
    rw [hE]
    simp only [NNReal.coe_div]
    exact ((((NNReal.tendsto_coe.2 (hcut.tendsto 0)).div (NNReal.tendsto_coe.2 (hcut.tendsto i))
      (hpos' i).ne').log (div_pos (hpos' 0) (hpos' i)).ne').const_mul τ⁻¹)
  · -- the heat operators are trace class
    refine lp.isTraceClass_diagonal _ ?_
    have hs : Summable fun i ↦ (b i : ℝ) ^ ((t : ℝ) / τ) / (b 0 : ℝ) ^ ((t : ℝ) / τ) :=
      (summable_rpow_limitSingularValues G L mT hu hβ htr hcut (div_pos ht hτ)).div_const _
    refine hs.congr fun i ↦ ?_
    rw [heatSymbol_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hE,
      NNReal.coe_div, ← Real.div_rpow (hpos' i).le (hpos' 0).le,
      Real.rpow_def_of_pos (div_pos (hpos' i) (hpos' 0)), ← inv_div, Real.log_inv]
    congr 1
    field_simp

end WilsonLoop

end CoreLean
