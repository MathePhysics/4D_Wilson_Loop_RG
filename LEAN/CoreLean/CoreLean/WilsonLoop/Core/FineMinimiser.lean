module

public import CoreLean.SFOneLayerTorus
public import CoreLean.WilsonLoop.Core.AliasField
public import CoreLean.WilsonLoop.Core.BondCurvature

/-!
# The minimiser at the trivial background on the whole fine lattice

Supplement `S-lem:alias-summability`(i): for every complex field `B` of `T^{(k)}` there is a
minimiser of `⟨∂A, ∂A⟩` among the complex fields `A` of the fine lattice with `Q_k A = B` (in the
source, `H_k B`), and every minimiser has its curvature.  Its part (ii) exhibits, for a plane wave
`B = c e^{ip·y}`, `p ≠ 0`, the minimiser `A_*`; its proof splits `A = A_{p'} + A_r` into the modes
at the aliases `p + l` of `p` and the others, the modes of distinct momenta are orthogonal, so that
the energy is the sum of the energies of the fibres, and on the fibre of `p` the amplitudes of
`A_*` minimise.  `Core/FibreMinimiser.lean` proves the minimality on the fibre
(`isLeast_fibreEnergy`); this file proves it over all the fields of the fine lattice, through
upstream's energy in momentum space fibre by fibre (`MomentumTorus.energy0_fibre`), and builds the
minimiser for every `B` from those of its plane waves.  The average preserves the sums of the
fields, which makes the differences of two solutions of `Q_k A = B` free of zero modes, so that
two minimisers differ by a gradient (`Core/BondCurvature.lean`).

## Main definitions

* `aliasMinimiserAt r q c`: the amplitudes at the aliases of the minimiser of the fibre of `q`
  with the average `c`.
* `Scales.minimiserField k B`: the minimiser of `⟨∂A, ∂A⟩` under `Q_k A = B`, the sum over the
  labels of the fields of the amplitudes `aliasMinimiserAt`.

## Main statements

* `MomentumTorus.energy0_cast`: upstream's `energy0` on `(ℤ/(2r + 1)K)^4` is `(2r + 1)⁻²` times
  `curvatureEnergy` (its spacing `a₀ = (2r + 1)⁻¹` against the units of the lattice).
* `MomentumTorus.hat_Qop_zero`: the transform of `Q_k A` at `0` is `n⁻⁴` times that of `A`.
* `Scales.sum_levelAverage_complex`, `Scales.sum_levelAverage`: **the average preserves the
  sums**, `Σ_y (Q_i A)(μ, y) = L^{-4i} Σ_x A(μ, x)`, for the complex fields and for the fields with
  values in a finite-dimensional real vector space; `Scales.sum_eq_zero_of_levelAverage_eq_zero`.
* `Scales.fam_sum_aliasField`: the families of amplitudes of the sums of fields of amplitudes at
  the aliases of the labels.
* `Scales.weightedWedgeNormSq_le_Fq_fam`, `Scales.curvatureEnergy_le_of_forall_Fq_fam_le`: the
  lower bound of the energy of a fibre of a solution of `Q_k A = B`, and the comparison of the
  energies fibre by fibre.
* `Scales.isMinOn_curvatureEnergy_minimiserField`,
  `Scales.exists_isMinOn_curvatureEnergy_levelAverage`: **`S-lem:alias-summability`(i), the
  existence**: `minimiserField B` minimises under `Q_k A = B`.
* `Scales.minimiserField_planeWaveField`, `Scales.isMinOn_curvatureEnergy_aliasMinimiserField`:
  **`S-lem:alias-summability`(ii)**, the minimiser of `c e^{ip·y}`, `p ≠ 0`, is `A_*`, which so
  minimises `⟨∂A, ∂A⟩` among all the complex fields of the fine lattice with
  `Q_k A = c e^{ip·y}`.
* `Scales.exists_eq_add_bondGradient_of_isMinOn`: two minimisers under `Q_k A = B` differ by a
  gradient.
* `re_symbolForm_minimalSymbol_eq_rhs`: the form of the minimal symbol `Δ̂_k` is upstream's right
  side of Core `eq:minimal-form`; `Scales.re_symbolForm_minimalSymbol_levelAverage_le`,
  `minimalFormLowerConst_mul_curvatureEnergy_le_re_symbolForm`: it is at most the energy of every
  `A` with `Q_k A = B`, and at least `γ'_0 ⟨∂¹B, ∂¹B⟩` for a real `B`.

## References

* Supplement `S-lem:alias-summability`(i), (ii), the proof of `S-lem:top-taylor`.  The existence
  of the minimiser (`S-lem:alias-summability`(i)) is proved as in Core `prop:momentum-space`(iv)
  (`eq:minimal-form`) and the proof of `S-lem:alias-summability`(ii); in the source the minimiser
  is `H_k B`, by Core `thm:landau-operators`(iv) with the gauge argument of the proof of
  `S-lem:alias-summability`(i).
* Core `prop:momentum-space`(i), (iv), `eq:average-symbols`, `eq:minimal-form`,
  `thm:landau-operators`(iv).
-/

@[expose] public section

open Finset CoreLean.MomentumSymbols

noncomputable section

namespace CoreLean

/-- The transform of a function read through the transport of the sites is the transform at the
transported label. -/
theorem TorusFourier.hat_comp_cast {N N' : ℕ} [NeZero N] [NeZero N'] (h : N = N')
    (f : Site N' → ℂ) (s : Site N) :
    TorusFourier.hat (fun z ↦ f (Site.cast h z)) s = TorusFourier.hat f (Site.cast h s) := by
  subst h
  rfl

namespace MomentumTorus

open TorusFourier WilsonLoop

variable (r K : ℕ) [NeZero K]

/-- **Upstream's energy is the energy in the units of the lattice, rescaled**: on the fine lattice
`(ℤ/(2r + 1)K)^4` of spacing `a₀ = (2r + 1)⁻¹`, `energy0 = Σ_z a₀⁴ ½ Σ_{μν} |a₀⁻¹ (∂A)_{μν}(z)|²`
is `(2r + 1)⁻² ⟨∂A, ∂A⟩` (`curvatureEnergy`), for a field read through the transport of the sites
to a lattice of the same size. -/
theorem energy0_cast {K' : ℕ} [NeZero K'] (h : NN r K = K') (A : Fin 4 × Site K' → ℂ) :
    energy0 r K (fun μ z ↦ A (μ, Site.cast h z)) =
      (((2 * r + 1 : ℕ) : ℝ) ^ 2)⁻¹ * curvatureEnergy A := by
  subst h
  have hn : ((2 * r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e (μ ν : Fin 4) (z : Site (NN r K)) :
      ‖d0 r K μ (fun z ↦ A (ν, Site.cast rfl z)) z -
          d0 r K ν (fun z ↦ A (μ, Site.cast rfl z)) z‖ ^ 2 =
        ((2 * r + 1 : ℕ) : ℝ) ^ 2 * ‖bondCurvature A μ ν z‖ ^ 2 := by
    rw [d0, d0, ← mul_sub, norm_mul, Complex.norm_natCast, mul_pow, bondCurvature_apply]
    rfl
  simp only [energy0, e, curvatureEnergy, mul_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  field_simp

/-- **The transform of `Q_k A` at `0`** (Core `eq:average-symbols` at `p = 0`): only the alias
`m = 0` contributes (upstream's `uk_shift_zero`), with `u_k(0) = v_μ(0) = 1`, so
`(Q_k A_μ)^(0) = n⁻⁴ Â_μ(0)`. -/
theorem hat_Qop_zero (A : Fin 4 → TorusFourier.Tor (NN r K) → ℂ) (μ : Fin 4) :
    hat (Qop r K A μ) 0 = (((2 * r + 1 : ℕ) : ℂ) ^ 4)⁻¹ * hat (A μ) 0 := by
  rw [hat_Qop_fam, sum_eq_single ⟨0, zero_mem_box r⟩]
  · simp [pk_zero, shift_zero, uk_zero, vs_zero, fam, Phi_zero]
  · intro m _ hm
    rw [pk_zero, uk_shift_zero r m.2 fun h ↦ hm (Subtype.ext h)]
    simp
  · simp

/-- **The energy fibre by fibre** (upstream's `energy0_fibre`), with the energy of a fibre written
`Fq` of the abstract fibre of `MomentumMinimal`. -/
theorem energy0_eq_sum_Fq (A : Fin 4 → TorusFourier.Tor (NN r K) → ℂ) :
    energy0 r K A = ((K : ℝ) ^ 4)⁻¹ *
      ∑ q, MomentumMinimal.Fq (aliasDsym r (pk K q)) (fam r K A q) :=
  energy0_fibre r K A

/-- **Comparison of the energies fibre by fibre**: if on every fibre the family of `A₀` has an
energy at most that of the family of `A`, then `energy0 A₀ ≤ energy0 A`. -/
theorem energy0_le_of_forall_Fq_le {A₀ A : Fin 4 → TorusFourier.Tor (NN r K) → ℂ}
    (h : ∀ q, MomentumMinimal.Fq (aliasDsym r (pk K q)) (fam r K A₀ q) ≤
      MomentumMinimal.Fq (aliasDsym r (pk K q)) (fam r K A q)) :
    energy0 r K A₀ ≤ energy0 r K A := by
  rw [energy0_eq_sum_Fq, energy0_eq_sum_Fq]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun q _ ↦ h q) (by positivity)

end MomentumTorus

namespace MomentumMinimal

/-- The energy of a family of amplitudes is nonnegative. -/
theorem Fq_nonneg {ι : Type*} [Fintype ι] (D a : ι → Fin 4 → ℂ) : 0 ≤ Fq D a := by
  rw [Fq_eq_sum_wedgeNormSq]
  exact sum_nonneg fun _ _ ↦ wedgeNormSq_nonneg _ _

/-- The family `0` has the energy `0`. -/
@[simp]
theorem Fq_zero {ι : Type*} [Fintype ι] (D : ι → Fin 4 → ℂ) : Fq D 0 = 0 := by
  simp [Fq]

end MomentumMinimal

namespace WilsonLoop

section Fibre

variable (r : ℕ) {K : ℕ} [NeZero K]

/-- **The energy of a multiple of the minimiser of a fibre** (`aliasMinimiser`): for `p ≠ 0` in
`[-π, π]^4`, `F(z â_*) = |z|² F(â_*)` is the least energy `Σ_{μν} σ_{μν} |∂¹ ∧ (z c)|²/2` of the
families with the average `z c` (`fibreEnergy_aliasMinimiser_eq_weightedWedgeNormSq`). -/
theorem Fq_smul_aliasMinimiser {p : Fin 4 → ℝ} (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0)
    (z : ℂ) (c : Fin 4 → ℂ) :
    MomentumMinimal.Fq (aliasDsym r p) (fun l : box r ↦ z • aliasMinimiser r p c l) =
      weightedWedgeNormSq (fun μ ν ↦ sigma r μ ν p) (d1sym p) (z • c) := by
  simp only [MomentumMinimal.Fq_eq_sum_wedgeNormSq, wedgeNormSq_smul_right, ← mul_sum,
    weightedWedgeNormSq_smul_right]
  congr 1
  rw [← MomentumMinimal.Fq_eq_sum_wedgeNormSq, ← fibreEnergy_eq_Fq,
    fibreEnergy_aliasMinimiser_eq_weightedWedgeNormSq _ hp hp0]

/-- **The amplitudes of the minimiser of the fibre of a label `q`** with the average `c`: the
minimiser `â_*` of `aliasMinimiser` at the momentum of `q` for `q ≠ 0`, and the amplitude `c` at
the alias `0` alone for `q = 0`, whose field `c` is constant. -/
def aliasMinimiserAt (q : Site K) (c : Fin 4 → ℂ) : (Fin 4 → ℤ) → Fin 4 → ℂ :=
  if q = 0 then Pi.single 0 c else aliasMinimiser r (momentum q) c

omit [NeZero K] in
@[simp]
theorem aliasMinimiserAt_zero (c : Fin 4 → ℂ) :
    aliasMinimiserAt r (0 : Site K) c = Pi.single 0 c :=
  ite_eq_left rfl

omit [NeZero K] in
@[simp]
theorem aliasMinimiserAt_of_ne_zero {q : Site K} (hq : q ≠ 0) (c : Fin 4 → ℂ) :
    aliasMinimiserAt r q c = aliasMinimiser r (momentum q) c :=
  ite_eq_right hq

/-- The minimiser of the fibre for the average `0` is `0`. -/
@[simp]
theorem aliasMinimiser_zero (p : Fin 4 → ℝ) : aliasMinimiser r p 0 = 0 := by
  funext m μ
  simp [aliasMinimiser, aliasAmplitude, aliasSigma]

omit [NeZero K] in
@[simp]
theorem aliasMinimiserAt_zero_right (q : Site K) : aliasMinimiserAt r q 0 = 0 := by
  by_cases hq : q = 0
  · subst hq
    simp
  · simp [hq]

/-- The amplitudes `aliasMinimiserAt` have the average `c`: for `q ≠ 0` by
`fibreAverage_aliasMinimiser`, and for `q = 0` since `u_k(0) = v_μ(0) = 1`. -/
theorem fibreAverage_aliasMinimiserAt (q : Site K) (c : Fin 4 → ℂ) :
    fibreAverage r (momentum q) (aliasMinimiserAt r q c) = c := by
  by_cases hq : q = 0
  · subst hq
    funext μ
    rw [aliasMinimiserAt, ite_eq_left rfl, momentum_eq_zero_iff.2 rfl, fibreAverage,
      sum_eq_single_of_mem 0 (zero_mem_box r) fun m _ hm ↦ by simp [hm]]
    simp [shift_zero, MomentumTorus.uk_zero, MomentumTorus.vs_zero]
  · rw [aliasMinimiserAt, ite_eq_right hq]
    exact fibreAverage_aliasMinimiser r (abs_momentum_le q)
      (fun h ↦ hq (momentum_eq_zero_iff.1 h)) c

/-- The amplitude `c` at the alias `0` of the momentum `0` alone has the energy `0`: the symbol
`∂(0) = 0` of the gradient vanishes there. -/
theorem Fq_smul_single_zero (z : ℂ) (c : Fin 4 → ℂ) :
    MomentumMinimal.Fq (aliasDsym r 0) (fun l : box r ↦ z • (Pi.single 0 c : (Fin 4 → ℤ) → _) l)
      = 0 := by
  rw [MomentumMinimal.Fq_eq_sum_wedgeNormSq]
  refine sum_eq_zero fun l _ ↦ ?_
  by_cases hl : (l : Fin 4 → ℤ) = 0
  · have h0 : dsym (2 * r + 1) 0 = 0 := funext (MomentumTorus.dsym_zero _)
    rw [aliasDsym, hl, shift_zero, h0]
    exact wedgeNormSq_zero_left _
  · simp [hl, wedgeNormSq_zero_right]

end Fibre

/-! ### The form of the minimal symbol on a torus -/

/-- The Fourier sum for the minimal symbol is upstream's right side of
Core `eq:minimal-form`, with zero momentum omitted on both sides. -/
theorem re_symbolForm_minimalSymbol_eq_rhs {K : ℕ} [NeZero K] (r : ℕ)
    (B : Fin 4 × Site K → ℂ) :
    (symbolForm (fun q ↦ minimalSymbol r (momentum q)) (bondTransform B)).re =
      MomentumTorus.rhs r K (fun μ y ↦ B (μ, y)) := by
  rw [MomentumTorus.rhs_spec, symbolForm, ← Complex.ofReal_natCast,
    ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
  simp only [re_minimalSymbol_form]
  rfl

/-- **The lower bound of `S-eq:coarse-action-bounds`** for a real field on the torus:
`γ'_0 ⟨∂¹B, ∂¹B⟩ ≤ ⟨B, Δ_k B⟩`, the sum of `minimalFormLowerConst_mul_curvatureNormSq_le` over the
momenta (upstream's `MomentumTorus.minimal_comparison`). -/
theorem minimalFormLowerConst_mul_curvatureEnergy_le_re_symbolForm
    {K : ℕ} [NeZero K] (r : ℕ) (B : Fin 4 × Site K → ℝ) :
    minimalFormLowerConst * curvatureEnergy B ≤
      (symbolForm (fun q ↦ minimalSymbol r (momentum q))
        (bondTransform (fun b ↦ (B b : ℂ)))).re := by
  rw [re_symbolForm_minimalSymbol_eq_rhs]
  have h := (MomentumTorus.minimal_comparison r K (fun μ y ↦ (B (μ, y) : ℂ))).1
  simpa only [MomentumTorus.energy1, MomentumTorus.d1, ← Complex.ofReal_sub,
    Complex.norm_real, curvatureEnergy, bondCurvature_apply, minimalFormLowerConst] using h

namespace Scales

variable (S : Scales) {i k : ℕ}

/-- **The average preserves the sums of the fields** (Core `eq:average-symbols` at `p = 0`):
`Σ_y (Q_i A)(μ, y) = L^{-4i} Σ_x A(μ, x)`, the means over `T^{(i)}` and over the fine lattice
agreeing (`MomentumTorus.hat_Qop_zero`). -/
theorem sum_levelAverage_complex (hi : i ≤ S.mT + S.k) (A : Fin 4 × Site S.size → ℂ) (μ : Fin 4) :
    ∑ y, S.levelAverage ℂ i hi A (μ, y) = (((S.L ^ i : ℕ) : ℂ) ^ 4)⁻¹ * ∑ x, A (μ, x) := by
  have h1 : ∑ y, S.levelAverage ℂ i hi A (μ, y) =
      TorusFourier.hat (MomentumTorus.Qop (Blocks.half S.L i) (S.cellNum i)
        (fun ν z ↦ A (ν, Site.cast (S.nn_half_cellNum hi) z)) μ) 0 := by
    simp [TorusFourier.hat, TorusFourier.ch_zero_left, levelAverage_complex_apply]
  rw [h1, MomentumTorus.hat_Qop_zero, TorusFourier.hat_comp_cast _ fun x ↦ A (μ, x), Site.cast_zero,
    Blocks.two_half_add_one S.odd_L, ← bondTransform_zero]
  rfl

/-- **The average preserves the sums of the fields**, for the fields with values in a
finite-dimensional real vector space `E`: `Σ_y (Q_i A)(μ, y) = L^{-4i} Σ_x A(μ, x)`.  In the
coordinates of a basis of `E` this is `sum_levelAverage_complex`, `Q_i` acting on the components
alike (`comp_levelAverage`). -/
theorem sum_levelAverage (hi : i ≤ S.mT + S.k) {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (A : Fin 4 × Site S.size → E) (μ : Fin 4) :
    ∑ y, S.levelAverage E i hi A (μ, y) = (((S.L ^ i : ℕ) : ℝ) ^ 4)⁻¹ • ∑ x, A (μ, x) := by
  let b := Module.finBasis ℝ E
  refine b.ext_elem fun j ↦ Complex.ofReal_injective ?_
  let f : E →ₗ[ℝ] ℂ := Complex.ofRealCLM.toLinearMap ∘ₗ b.coord j
  have h := S.sum_levelAverage_complex hi (f ∘ A) μ
  rw [← Scales.comp_levelAverage] at h
  simpa [f, map_sum] using h

/-- **`Q_i A = 0` makes the sums of the fields vanish** (`sum_levelAverage`), for the fields with
values in a finite-dimensional real vector space: the solutions of `Q_i A = B` differ by fields
without zero mode. -/
theorem sum_eq_zero_of_levelAverage_eq_zero (hi : i ≤ S.mT + S.k) {E : Type*} [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] {A : Fin 4 × Site S.size → E}
    (hA : S.levelAverage E i hi A = 0) (μ : Fin 4) : ∑ x, A (μ, x) = 0 := by
  have h := S.sum_levelAverage hi A μ
  simp only [hA, Pi.zero_apply, sum_const_zero] at h
  exact (smul_eq_zero.1 h.symm).resolve_left
    (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (pow_pos S.L_pos _).ne')))

/-- **The families of amplitudes of a field of the fine lattice are its transforms at the labels
of the aliases**: read on upstream's fine lattice, the family of the fibre of `q`
(`MomentumTorus.fam`) is `m ↦ L^{-4k} Ǎ(q̃ + Km)` (`aliasLabel`). -/
theorem fam_eq_bondTransform (hk : k ≤ S.mT + S.k) (A : Fin 4 × Site S.size → ℂ)
    (q : Site (S.cellNum k)) (m : box (Blocks.half S.L k)) (μ : Fin 4) :
    MomentumTorus.fam (Blocks.half S.L k) (S.cellNum k)
        (fun ν z ↦ A (ν, Site.cast (S.nn_half_cellNum hk) z)) q m μ =
      (((S.L ^ k : ℕ) : ℂ) ^ 4)⁻¹ * bondTransform A (aliasLabel S.size q m) μ := by
  have hcast : Site.cast (S.nn_half_cellNum hk) (MomentumTorus.Phi (Blocks.half S.L k)
      (S.cellNum k) q m) = aliasLabel S.size q m :=
    Site.cast_intCast _ _
  rw [MomentumTorus.fam, TorusFourier.hat_comp_cast _ fun x ↦ A (μ, x), hcast,
    Blocks.two_half_add_one S.odd_L]
  rfl

/-- **The transform of the field of the amplitudes at the aliases of `q`, at the label of an alias
of `q'`**: `|T^{(0)}|⁴ a(m)` for `q = q'` (`bondTransform_aliasField_aliasLabel`) and `0`
otherwise, the labels of the aliases of distinct labels being distinct (`castHom_aliasLabel`). -/
theorem bondTransform_aliasField_aliasLabel_eq_ite (hk : k ≤ S.mT + S.k)
    (q q' : Site (S.cellNum k)) (a : (Fin 4 → ℤ) → Fin 4 → ℂ) {m : Fin 4 → ℤ}
    (hm : m ∈ box (Blocks.half S.L k)) :
    bondTransform (aliasField (Blocks.half S.L k) S.size q a) (aliasLabel S.size q' m) =
      if q = q' then ((S.size : ℂ) ^ 4) • a m else 0 := by
  split_ifs with hq
  · subst hq
    exact bondTransform_aliasField_aliasLabel (by rw [← S.nn_half_cellNum hk, MomentumTorus.NN])
      q a hm
  · rw [bondTransform_aliasField, filter_false_of_mem, sum_empty, smul_zero]
    intro m' _ he
    refine hq (funext fun ν ↦ ?_)
    have hdvd : S.cellNum k ∣ S.size := ⟨2 * Blocks.half S.L k + 1, by
      rw [← S.nn_half_cellNum hk, MomentumTorus.NN, mul_comm]⟩
    have := congrArg (ZMod.castHom hdvd (ZMod (S.cellNum k))) (congrFun he ν)
    rwa [castHom_aliasLabel, castHom_aliasLabel] at this

/-- **The families of a sum of fields of amplitudes at the aliases of the labels**: the family of
the fibre of `q` of `Σ_{q'} Σ_m a_{q'}(m) e^{i(p' + 2πm)·x}` is `K⁴ a_q`, `K` the side of
`T^{(k)}`: the modes of distinct momenta are orthogonal. -/
theorem fam_sum_aliasField (hk : k ≤ S.mT + S.k)
    (a : Site (S.cellNum k) → (Fin 4 → ℤ) → Fin 4 → ℂ) (q : Site (S.cellNum k))
    (m : box (Blocks.half S.L k)) (μ : Fin 4) :
    MomentumTorus.fam (Blocks.half S.L k) (S.cellNum k)
        (fun ν z ↦ (∑ q', aliasField (Blocks.half S.L k) S.size q' (a q'))
          (ν, Site.cast (S.nn_half_cellNum hk) z)) q m μ =
      ((S.cellNum k : ℂ) ^ 4) * a q m μ := by
  have hn : (((S.L ^ k : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (pow_pos S.L_pos _).ne'
  rw [S.fam_eq_bondTransform hk, ← coe_bondTransformEquiv, map_sum, coe_bondTransformEquiv]
  simp only [Finset.sum_apply, S.bondTransform_aliasField_aliasLabel_eq_ite hk _ q _ m.2, ite_apply,
    Pi.zero_apply,
    sum_ite_eq', mem_univ, ite_true, Pi.smul_apply, smul_eq_mul]
  rw [← S.L_pow_mul_cellNum hk, Nat.cast_mul]
  field_simp

/-- **The energy of the fibre of a solution of `Q_k A = B`, at a label `q ≠ 0`**, is at least the
least energy `Σ_{μν} σ_{μν} |∂¹ ∧ B̌(q)|²/2` of the families with the average `B̌(q)` (upstream's
`fibre_minimum`, Core `eq:minimal-form`): the average of the family of `A` on the fibre of `q` is
the transform of `Q_k A` at `q` (`MomentumTorus.hat_Qop_fam`, Core `eq:average-symbols`). -/
theorem weightedWedgeNormSq_le_Fq_fam (hk : k ≤ S.mT + S.k) {q : Site (S.cellNum k)}
    (hq : q ≠ 0) {A : Fin 4 × Site S.size → ℂ} {B : Fin 4 × Site (S.cellNum k) → ℂ}
    (hA : S.levelAverage ℂ k hk A = B) :
    weightedWedgeNormSq (fun μ ν ↦ sigma (Blocks.half S.L k) μ ν (momentum q))
        (d1sym (momentum q)) (bondTransform B q) ≤
      MomentumMinimal.Fq (aliasDsym (Blocks.half S.L k) (momentum q))
        (MomentumTorus.fam (Blocks.half S.L k) (S.cellNum k)
          (fun ν z ↦ A (ν, Site.cast (S.nn_half_cellNum hk) z)) q) := by
  have hadm (μ : Fin 4) : ∑ l : box (Blocks.half S.L k),
      (uk (2 * Blocks.half S.L k + 1) (shift (MomentumTorus.pk (S.cellNum k) q) l) : ℂ) *
        vs (2 * Blocks.half S.L k + 1) (shift (MomentumTorus.pk (S.cellNum k) q) l μ) *
          MomentumTorus.fam (Blocks.half S.L k) (S.cellNum k)
            (fun ν z ↦ A (ν, Site.cast (S.nn_half_cellNum hk) z)) q l μ = bondTransform B q μ := by
    rw [← MomentumTorus.hat_Qop_fam]
    have hQ : MomentumTorus.Qop (Blocks.half S.L k) (S.cellNum k)
        (fun ν z ↦ A (ν, Site.cast (S.nn_half_cellNum hk) z)) μ = fun y ↦ B (μ, y) :=
      funext fun y ↦ by
        have := S.levelAverage_complex_apply hk A (μ, y)
        rw [hA] at this
        exact this.symm
    rw [hQ]
    rfl
  exact (fibre_minimum _ (MomentumTorus.pk_le _ q)
    (fun h ↦ hq ((MomentumTorus.pk_eq_zero _ q).1 h)) _).1 _ hadm

/-- **Comparison of the energies fibre by fibre** (Core `prop:momentum-space`(iv), the
orthogonality of the modes): if on every fibre the family of `A₀` has an energy at most that of
the family of `A` (`MomentumTorus.fam`, on upstream's fine lattice), then
`⟨∂A₀, ∂A₀⟩ ≤ ⟨∂A, ∂A⟩` (`MomentumTorus.energy0_le_of_forall_Fq_le`,
`MomentumTorus.energy0_cast`). -/
theorem curvatureEnergy_le_of_forall_Fq_fam_le (hk : k ≤ S.mT + S.k)
    {A₀ A : Fin 4 × Site S.size → ℂ}
    (h : ∀ q : Site (S.cellNum k), MomentumMinimal.Fq (aliasDsym (Blocks.half S.L k) (momentum q))
        (MomentumTorus.fam (Blocks.half S.L k) (S.cellNum k)
          (fun ν z ↦ A₀ (ν, Site.cast (S.nn_half_cellNum hk) z)) q) ≤
      MomentumMinimal.Fq (aliasDsym (Blocks.half S.L k) (momentum q))
        (MomentumTorus.fam (Blocks.half S.L k) (S.cellNum k)
          (fun ν z ↦ A (ν, Site.cast (S.nn_half_cellNum hk) z)) q)) :
    curvatureEnergy A₀ ≤ curvatureEnergy A := by
  have h0 := MomentumTorus.energy0_le_of_forall_Fq_le _ _ h
  rw [MomentumTorus.energy0_cast, MomentumTorus.energy0_cast] at h0
  exact le_of_mul_le_mul_left h0 (by positivity)

/-- **The minimiser of `⟨∂A, ∂A⟩` under `Q_k A = B`**, for every complex field `B` of `T^{(k)}`
(Supplement `S-lem:alias-summability`(i); proved as in Core `prop:momentum-space`(iv)
(`eq:minimal-form`) and the proof of `S-lem:alias-summability`(ii); in the source the minimiser is
`H_k B`, by Core `thm:landau-operators`(iv) with the gauge argument of the proof of
`S-lem:alias-summability`(i), up to a gradient): the sum over the labels `q` of `T^{(k)}` of the
fields of the amplitudes `aliasMinimiserAt` at the aliases of `q`, with the averages
`K^{-4} B̌(q)`, `K` the side of `T^{(k)}`; for `B = c e^{ip·y}`, `p ≠ 0`, it is `A_*`
(`minimiserField_planeWaveField`). -/
def minimiserField (k : ℕ) (B : Fin 4 × Site (S.cellNum k) → ℂ) : Fin 4 × Site S.size → ℂ :=
  ∑ q, aliasField (Blocks.half S.L k) S.size q
    (aliasMinimiserAt (Blocks.half S.L k) q (((S.cellNum k : ℂ) ^ 4)⁻¹ • bondTransform B q))

/-- **The minimiser satisfies the constraint**: `Q_k (minimiserField B) = B`, the average of the
field of the label `q` being the plane wave `K^{-4} B̌(q) e^{ip·y}` (`levelAverage_aliasField_self`,
`fibreAverage_aliasMinimiserAt`), and `B` the sum of these (the Fourier inversion). -/
theorem levelAverage_minimiserField (hk : k ≤ S.mT + S.k) (B : Fin 4 × Site (S.cellNum k) → ℂ) :
    S.levelAverage ℂ k hk (S.minimiserField k B) = B := by
  rw [minimiserField, map_sum]
  simp only [S.levelAverage_aliasField_self hk, fibreAverage_aliasMinimiserAt]
  refine bondTransformEquiv.injective (funext fun θ ↦ ?_)
  have hK : ((S.cellNum k : ℂ) ^ 4) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne _))
  rw [coe_bondTransformEquiv, bondTransform_sum_planeWaveField, sum_filter, sum_ite_eq',
    ite_eq_left (mem_univ θ), smul_smul, mul_inv_cancel₀ hK, one_smul]

/-- **The minimiser minimises** (Supplement `S-lem:alias-summability`(i), the existence of a
minimiser): `minimiserField B` minimises `⟨∂A, ∂A⟩` among the complex fields `A` of the fine
lattice with `Q_k A = B`.  The energies compare fibre by fibre
(`curvatureEnergy_le_of_forall_Fq_fam_le`): on the fibre of `q` the family of `minimiserField B` is
`K⁴` times its amplitudes (`fam_sum_aliasField`), which for `q ≠ 0` have the least energy of the
families with the average `B̌(q)` (`Fq_smul_aliasMinimiser`, `weightedWedgeNormSq_le_Fq_fam`), and
for `q = 0` the energy `0` (`Fq_smul_single_zero`). -/
theorem isMinOn_curvatureEnergy_minimiserField (hk : k ≤ S.mT + S.k)
    (B : Fin 4 × Site (S.cellNum k) → ℂ) :
    IsMinOn curvatureEnergy {A | S.levelAverage ℂ k hk A = B} (S.minimiserField k B) := by
  intro A (hA : S.levelAverage ℂ k hk A = B)
  refine S.curvatureEnergy_le_of_forall_Fq_fam_le hk fun q ↦ ?_
  have hfam : MomentumTorus.fam (Blocks.half S.L k) (S.cellNum k)
      (fun ν z ↦ S.minimiserField k B (ν, Site.cast (S.nn_half_cellNum hk) z)) q =
        fun l : box _ ↦ ((S.cellNum k : ℂ) ^ 4) • aliasMinimiserAt (Blocks.half S.L k) q
          (((S.cellNum k : ℂ) ^ 4)⁻¹ • bondTransform B q) l :=
    funext fun l ↦ funext fun μ ↦ S.fam_sum_aliasField hk _ q l μ
  rw [hfam]
  by_cases hq : q = 0
  · subst hq
    refine le_of_eq_of_le ?_ (MomentumMinimal.Fq_nonneg _ _)
    simp only [aliasMinimiserAt, ite_true, momentum_eq_zero_iff.2 rfl]
    exact Fq_smul_single_zero _ _ _
  · simp only [aliasMinimiserAt, hq, ite_false]
    rw [Fq_smul_aliasMinimiser _ (abs_momentum_le q) (fun h ↦ hq (momentum_eq_zero_iff.1 h)),
      smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne _))), one_smul]
    exact S.weightedWedgeNormSq_le_Fq_fam hk hq hA

/-- **A minimiser of `⟨∂A, ∂A⟩` under `Q_k A = B` exists**, for every complex field `B` of
`T^{(k)}` (Supplement `S-lem:alias-summability`(i); proved as in Core `prop:momentum-space`(iv)
(`eq:minimal-form`) and the proof of `S-lem:alias-summability`(ii); in the source the minimiser is
`H_k B`, by Core `thm:landau-operators`(iv) with the gauge argument of the proof of
`S-lem:alias-summability`(i)): `minimiserField B`. -/
theorem exists_isMinOn_curvatureEnergy_levelAverage (hk : k ≤ S.mT + S.k)
    (B : Fin 4 × Site (S.cellNum k) → ℂ) :
    ∃ A, S.levelAverage ℂ k hk A = B ∧
      IsMinOn curvatureEnergy {A' | S.levelAverage ℂ k hk A' = B} A :=
  ⟨_, S.levelAverage_minimiserField hk B, S.isMinOn_curvatureEnergy_minimiserField hk B⟩

/-- **The minimiser of a plane wave is `A_*`**: for a label `q ≠ 0` of `T^{(k)}`,
`minimiserField (c e^{ip·y}) = A_*` (`aliasMinimiserField`), the transform of the plane wave
vanishing off `q` (`bondTransform_planeWaveField`) and the amplitudes of the average `0` vanishing
(`aliasMinimiserAt_zero_right`). -/
theorem minimiserField_planeWaveField {q : Site (S.cellNum k)} (hq : q ≠ 0) (c : Fin 4 → ℂ) :
    S.minimiserField k (planeWaveField q c) = S.aliasMinimiserField k q c := by
  have hK : ((S.cellNum k : ℂ) ^ 4) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne _))
  rw [minimiserField, sum_eq_single_of_mem q (mem_univ q) fun q' _ hq' ↦ ?_]
  · rw [bondTransform_planeWaveField, ite_eq_left rfl, smul_smul, inv_mul_cancel₀ hK, one_smul,
      aliasMinimiserAt_of_ne_zero _ hq, aliasMinimiserField]
  · rw [bondTransform_planeWaveField, ite_eq_right hq', smul_zero, aliasMinimiserAt_zero_right]
    exact sum_eq_zero fun m _ ↦ funext fun b ↦ by simp [planeWaveField]

/-- **The minimiser `A_*` of a plane wave minimises** (the proof of Supplement
`S-lem:alias-summability`(ii)): the minimiser `A_*` (`aliasMinimiserField`) of the plane wave
`c e^{ip·y}` of a label `q ≠ 0` of `T^{(k)}` minimises `⟨∂A, ∂A⟩` among the complex fields of the
fine lattice with `Q_k A = c e^{ip·y}`; it is `minimiserField (c e^{ip·y})`
(`minimiserField_planeWaveField`, `isMinOn_curvatureEnergy_minimiserField`). -/
theorem isMinOn_curvatureEnergy_aliasMinimiserField (hk : k ≤ S.mT + S.k)
    {q : Site (S.cellNum k)} (hq : q ≠ 0) (c : Fin 4 → ℂ) :
    IsMinOn curvatureEnergy {A | S.levelAverage ℂ k hk A = planeWaveField q c}
      (S.aliasMinimiserField k q c) :=
  S.minimiserField_planeWaveField hq c ▸ S.isMinOn_curvatureEnergy_minimiserField hk _

/-- **Two minimisers of `⟨∂A, ∂A⟩` under `Q_k A = B` differ by a gradient**: they have the same
curvature (`bondCurvature_eq_of_isMinOn`, the constraint set being convex) and the same sums
(`sum_eq_zero_of_levelAverage_eq_zero`), and the discrete Poincaré lemma applies
(`exists_eq_add_bondGradient_of_bondCurvature_eq`; the proof of Supplement `S-lem:top-taylor`,
"The gauge parameter"). -/
theorem exists_eq_add_bondGradient_of_isMinOn (hk : k ≤ S.mT + S.k)
    {B : Fin 4 × Site (S.cellNum k) → ℂ} {A₁ A₂ : Fin 4 × Site S.size → ℂ}
    (h₁ : S.levelAverage ℂ k hk A₁ = B) (h₂ : S.levelAverage ℂ k hk A₂ = B)
    (hA₁ : IsMinOn curvatureEnergy {A | S.levelAverage ℂ k hk A = B} A₁)
    (hA₂ : IsMinOn curvatureEnergy {A | S.levelAverage ℂ k hk A = B} A₂) :
    ∃ l : Site S.size → ℂ, A₂ = A₁ + bondGradient ℂ l := by
  have hs : Convex ℝ {A | S.levelAverage ℂ k hk A = B} :=
    (convex_singleton B).linear_preimage (S.levelAverage ℂ k hk)
  refine exists_eq_add_bondGradient_of_bondCurvature_eq
    (bondCurvature_eq_of_isMinOn hs h₂ h₁ hA₂ hA₁) fun μ ↦ ?_
  have := S.sum_eq_zero_of_levelAverage_eq_zero hk (A := A₂ - A₁)
    (by rw [map_sub, h₁, h₂, sub_self]) μ
  simpa only [Pi.sub_apply, sum_sub_distrib, sub_eq_zero] using this

/-- Core `eq:minimal-form` as a bound on an arbitrary lift. The alias minimiser
of `isMinOn_curvatureEnergy_aliasMinimiserField` is one possible lift of a wave. -/
theorem re_symbolForm_minimalSymbol_levelAverage_le (hk : k ≤ S.mT + S.k)
    (A : Fin 4 × Site S.size → ℂ) :
    (symbolForm (fun q ↦ minimalSymbol (Blocks.half S.L k) (momentum q))
      (bondTransform (S.levelAverage ℂ k hk A))).re ≤
        (((S.L : ℝ) ^ k) ^ 2)⁻¹ * curvatureEnergy A := by
  rw [re_symbolForm_minimalSymbol_eq_rhs]
  have h := MomentumTorus.minimal_lower (Blocks.half S.L k) (S.cellNum k)
    (fun μ y ↦ S.levelAverage ℂ k hk A (μ, y))
    (fun μ z ↦ A (μ, Site.cast (S.nn_half_cellNum hk) z))
    (fun μ ↦ funext fun y ↦ (S.levelAverage_complex_apply hk A (μ, y)).symm)
  rwa [MomentumTorus.energy0_cast, Blocks.two_half_add_one S.odd_L, Nat.cast_pow] at h

end Scales

end WilsonLoop

end CoreLean
