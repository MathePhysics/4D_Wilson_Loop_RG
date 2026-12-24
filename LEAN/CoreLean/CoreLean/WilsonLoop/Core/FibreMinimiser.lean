module

public import CoreLean.WilsonLoop.Core.AliasMinimiser
public import CoreLean.WilsonLoop.Core.MinimalSymbol

@[expose] public section

/-!
# The minimiser on one fibre

Core `prop:momentum-space`(iv) computes the minimal form `⟨B, Δ_k B⟩` fibre by fibre: on the
fibre `{p + l}_l` of a momentum `p ≠ 0` of `T^{(k)}`, the minimum of
`F(a) = ½ Σ_l Σ_{μν} |∂_μ(p + l) a_ν(l) - ∂_ν(p + l) a_μ(l)|²` over the families `a` of amplitudes
at the aliases with the average `Σ_l u_k(p + l) v_μ(p + l) a_μ(l) = b_μ` is
`Δ̂_k(p)[b] = ½ Σ_{μν} σ_{μν}(p) |∂¹_μ(p) b_ν - ∂¹_ν(p) b_μ|²`.  Upstream proves this as
`MomentumMinimal.fibre_min` (an abstract fibre) and `MomentumSymbols.fibre_minimum` (the fibre of
the symbols), with the minimiser only asserted to exist.  This file names the minimiser and proves
that it is one:

* `MomentumMinimal.fibreMinimiser`: the explicit minimiser `a_*(l) = Δ(l)⁻¹ \overline{w(l)} λ̂ +
  α(l) ∂(l)` of the proof of `fibre_min` (Supplement `S-lem:alias-summability`(ii)), with
  `MomentumMinimal.adm_fibreMinimiser` (it is admissible), `Fq_fibreMinimiser_le` (it minimises
  `F`), `Fq_fibreMinimiser_eq` (`F(a_*) = Σ_μ φ_μ |λ̂_μ|²`) and `Fq_fibreMinimiser` (`F(a_*) = V`),
  on an abstract fibre, through the dual vectors `MomentumMinimal.fibreDual`;
* `MomentumMinimal.isLeast_Fq`: upstream's `fibre_min` as a least element, `V` the least value of
  `F` on the admissible families;
* `WilsonLoop.isLeast_Fq_aliasDsym`, `WilsonLoop.VF_aliasDsym_aliasWeight`: upstream's
  `fibre_minimum` as a least element, with the least value the weighted wedge norm
  `½ Σ_{μν} σ_{μν}(p) |∂¹_μ(p) b_ν - ∂¹_ν(p) b_μ|²` (`weightedWedgeNormSq`), extended to the
  fibre `p = 0` (value `0`), and so `V` for the fibre of `p ≠ 0` is that weighted wedge norm;
* `WilsonLoop.fibreAverage r p a`, `WilsonLoop.fibreEnergy r p a`: the average and the energy of a
  family of amplitudes at the aliases `m ∈ box r` of `p`, for `L^k = 2r + 1`;
* `WilsonLoop.fibreEnergy_image_fibreAverage`: the energies with the average `b` are those of the
  abstract fibre of `p`;
* `WilsonLoop.weightedWedgeNormSq_le_fibreEnergy`: `½ Σ_{μν} σ_{μν}(p) |∂¹_μ b_ν - ∂¹_ν b_μ|² ≤
  F(a)` for every `a` with the average `b`, for every `p ∈ [-π, π]^4`;
* `WilsonLoop.aliasMinimiser_eq_fibreMinimiser`: the minimiser `â_*` of
  `S-lem:alias-summability`(ii) (`aliasMinimiser`) is `fibreMinimiser` for the fibre of `p`
  (`aliasDsym`, `aliasWeight`);
* `WilsonLoop.fibreAverage_aliasMinimiser`,
  `WilsonLoop.fibreEnergy_aliasMinimiser_eq_weightedWedgeNormSq`: `â_*` has the average `b` and the
  energy `½ Σ_{μν} σ_{μν}(p) |∂¹_μ b_ν - ∂¹_ν b_μ|²`: it is upstream's minimiser of
  `fibre_minimum`, named;
* `WilsonLoop.isLeast_fibreEnergy_weightedWedgeNormSq`: the weighted wedge norm is the least energy
  of the families with the average `b`, for every `p ∈ [-π, π]^4` (Core `eq:minimal-form` on one
  fibre).

The statements `re_minimalSymbol_form_le_fibreEnergy`, `fibreEnergy_aliasMinimiser` and
`isLeast_fibreEnergy` are the same with the value written `Δ̂_k(p)[b] = Re (b^* Δ̂_k(p) b)`
(`re_minimalSymbol_form`).

## Implementation notes

The proofs of `Fq_fibreMinimiser_le` and `Fq_fibreMinimiser` are the dual-vector argument of
upstream's `fibre_min`, which proves the same facts inside an existential.  They are not derived
from `fibre_min`: that would add the hypothesis `u(l₀) ≠ 0`, which neither the minimality nor the
value needs (only the admissibility of `a_*` does).  Restating `fibre_min` with the explicit
minimiser (an upstream candidate) would make the two one proof.  The value `Σ_μ φ_μ |λ̂_μ|² = V`
is computed by the weighted Lagrange identity (`weightedWedgeNormSq_mul_eq_sum`).  The value
`V = ½ Σ σ_{μν} |∂¹_μ b_ν - ∂¹_ν b_μ|²` of the fibre of `p` follows from the uniqueness of least
elements, against upstream's `fibre_minimum`, rather than from `σ_{μν} = (S φ_μ φ_ν)⁻¹`.

## References

* Core `prop:momentum-space`(iv), `eq:minimal-form`.
* Supplement `S-lem:alias-summability`(ii).
-/

open Finset Matrix CoreLean.MomentumSymbols

noncomputable section

namespace CoreLean.MomentumMinimal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Minimiser

variable (D w : ι → Fin 4 → ℂ) (d b : Fin 4 → ℂ) (u : ι → ℝ) (l0 : ι)

/-- **`τ = S⁻¹ Σ_λ \overline{∂¹_λ} b_λ / φ_λ`** of the minimiser on a fibre (`σ` of Supplement
`S-lem:alias-summability`(ii)). -/
def fibreTau : ℂ :=
  (∑ μ, starRingEnd ℂ (d μ) * b μ / (phiF D w μ : ℂ)) / (SF D w d : ℂ)

/-- **`λ̂_μ = φ_μ⁻¹ (b_μ - τ ∂¹_μ)`** of the minimiser on a fibre (Supplement
`S-lem:alias-summability`(ii)). -/
def fibreAmp (μ : Fin 4) : ℂ :=
  (b μ - fibreTau D w d b * d μ) / (phiF D w μ : ℂ)

/-- **The minimiser on a fibre** (the minimiser of the proof of upstream's `fibre_min`, Supplement
`S-lem:alias-summability`(ii)): `a_*(l) = Δ(l)⁻¹ \overline{w(l)} λ̂ + α(l) ∂(l)`, with
`α(l₀) = τ / u(l₀)` and `α(l) = 0` for `l ≠ l₀`. -/
def fibreMinimiser : ι → Fin 4 → ℂ := fun l μ ↦
  starRingEnd ℂ (w l μ) * fibreAmp D w d b μ / (nsq (D l) : ℂ) +
    (if l = l0 then fibreTau D w d b / (u l0 : ℂ) else 0) * D l μ

/-- **The dual vectors** `v(l) = \overline{w(l)} λ̂` of the minimiser on a fibre (the proof of
upstream's `fibre_min`): `a_*(l) = Δ(l)⁻¹ v(l) + α(l) ∂(l)` (`fibreMinimiser_eq`). -/
def fibreDual (l : ι) (μ : Fin 4) : ℂ :=
  starRingEnd ℂ (w l μ) * fibreAmp D w d b μ

variable {D w d b u}

omit [DecidableEq ι] in
/-- `b = φ λ̂ + τ ∂¹`. -/
theorem eq_phiF_mul_fibreAmp_add (hφ : ∀ μ, 0 < phiF D w μ) (μ : Fin 4) :
    b μ = (phiF D w μ : ℂ) * fibreAmp D w d b μ + fibreTau D w d b * d μ := by
  have : (phiF D w μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hφ μ).ne'
  simp only [fibreAmp]
  field_simp
  ring

omit [DecidableEq ι] in
/-- `λ̂ ⊥ ∂¹`: `Σ_μ \overline{∂¹_μ} λ̂_μ = 0`. -/
theorem ip_fibreAmp (hφ : ∀ μ, 0 < phiF D w μ) (hS : 0 < SF D w d) :
    ip d (fibreAmp D w d b) = 0 := by
  have hφC (μ : Fin 4) : (phiF D w μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hφ μ).ne'
  have hSC : (SF D w d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hS.ne'
  have hS' : (SF D w d : ℂ) = ∑ μ, starRingEnd ℂ (d μ) * d μ / (phiF D w μ : ℂ) := by
    unfold SF
    push_cast
    exact sum_congr rfl fun μ _ ↦ by rw [Complex.conj_mul']
  have e : ip d (fibreAmp D w d b) = (∑ μ, starRingEnd ℂ (d μ) * b μ / (phiF D w μ : ℂ)) -
      fibreTau D w d b * SF D w d := by
    rw [hS', mul_sum, ← sum_sub_distrib]
    unfold ip fibreAmp
    exact sum_congr rfl fun μ _ ↦ by have := hφC μ; field_simp
  rw [e, fibreTau]
  field_simp
  ring

/-- **The minimiser is admissible**: `Σ_l w_μ(l) a_{*,μ}(l) = b_μ`. -/
theorem adm_fibreMinimiser (hΔ : ∀ l, 0 < nsq (D l)) (hφ : ∀ μ, 0 < phiF D w μ)
    (hwd : ∀ l μ, w l μ * D l μ = (u l : ℂ) * d μ) (hu0 : u l0 ≠ 0) :
    Adm w b (fibreMinimiser D w d b u l0) := by
  intro μ
  have hΔC (l : ι) : (nsq (D l) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hΔ l).ne'
  have hu0C : (u l0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu0
  have e1 : ∑ l, w l μ * fibreMinimiser D w d b u l0 l μ =
      fibreAmp D w d b μ * (phiF D w μ : ℂ) +
        ∑ l, (if l = l0 then fibreTau D w d b / (u l0 : ℂ) else 0) * (w l μ * D l μ) := by
    simp only [fibreMinimiser, mul_add, sum_add_distrib]
    congr 1
    · unfold phiF
      push_cast
      rw [mul_sum]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [← Complex.mul_conj' (w l μ)]
      have := hΔC l
      field_simp
    · exact sum_congr rfl fun l _ ↦ by ring
  rw [e1]
  simp only [hwd, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [eq_phiF_mul_fibreAmp_add (d := d) (b := b) hφ μ]
  field_simp

omit [DecidableEq ι] in
/-- `v(l) ⊥ ∂(l)`: `Σ_μ \overline{∂_μ(l)} v_μ(l) = 0`. -/
theorem ip_fibreDual (hφ : ∀ μ, 0 < phiF D w μ) (hS : 0 < SF D w d)
    (hwd : ∀ l μ, w l μ * D l μ = (u l : ℂ) * d μ) (l : ι) :
    ip (D l) (fibreDual D w d b l) = 0 := by
  have e : ip (D l) (fibreDual D w d b l) = (u l : ℂ) * ip d (fibreAmp D w d b) := by
    unfold ip
    rw [mul_sum]
    refine sum_congr rfl fun μ _ ↦ ?_
    have h := congrArg (starRingEnd ℂ) (hwd l μ)
    simp only [map_mul, Complex.conj_ofReal] at h
    calc starRingEnd ℂ (D l μ) * fibreDual D w d b l μ =
        (starRingEnd ℂ (w l μ) * starRingEnd ℂ (D l μ)) * fibreAmp D w d b μ := by
          simp only [fibreDual]; ring
      _ = (u l : ℂ) * (starRingEnd ℂ (d μ) * fibreAmp D w d b μ) := by rw [h]; ring
  rw [e, ip_fibreAmp hφ hS, mul_zero]

omit [DecidableEq ι] in
/-- `Σ_l |v(l)|²/Δ(l) = Σ_μ φ_μ |λ̂_μ|²`. -/
theorem sum_nsq_fibreDual_div :
    ∑ l, nsq (fibreDual D w d b l) / nsq (D l) = ∑ μ, phiF D w μ * ‖fibreAmp D w d b μ‖ ^ 2 := by
  simp only [nsq, fibreDual, norm_mul, Complex.norm_conj, mul_pow, sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [phiF, sum_mul]
  exact sum_congr rfl fun l _ ↦ by simp only [nsq]; ring

omit [DecidableEq ι] in
/-- **The value of the minimiser as a sum over the directions**: `Σ_μ φ_μ |λ̂_μ|² = V`.  With
`ρ_μ = φ_μ⁻¹` and `b = φ λ̂ + τ ∂¹`, `V = S⁻¹ ½ Σ_{μν} ρ_μ ρ_ν |∂¹_μ b_ν - ∂¹_ν b_μ|²`
(`VF_eq_inv_mul_weightedWedgeNormSq`) is `S⁻¹ |∂¹|_ρ² |φ λ̂|_ρ² = Σ_μ φ_μ |λ̂_μ|²` by the
weighted Lagrange identity, since `φ λ̂ ⊥_ρ ∂¹` (`ip_fibreAmp`). -/
theorem sum_phiF_mul_norm_fibreAmp_sq (hφ : ∀ μ, 0 < phiF D w μ) (hS : 0 < SF D w d) :
    ∑ μ, phiF D w μ * ‖fibreAmp D w d b μ‖ ^ 2 = VF D w d b := by
  set y : Fin 4 → ℂ := fun μ ↦ (phiF D w μ : ℂ) * fibreAmp D w d b μ
  have hb : b = y + fibreTau D w d b • d := funext fun μ ↦ eq_phiF_mul_fibreAmp_add hφ μ
  have hdy : ∑ μ, ((phiF D w μ)⁻¹ : ℝ) * (starRingEnd ℂ (d μ) * y μ) = 0 := by
    rw [← ip_fibreAmp (b := b) hφ hS, ip]
    refine sum_congr rfl fun μ _ ↦ ?_
    have : (phiF D w μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hφ μ).ne'
    simp only [y]
    push_cast
    field_simp
  have hd : ∑ μ, (phiF D w μ)⁻¹ * ‖d μ‖ ^ 2 = SF D w d :=
    sum_congr rfl fun μ _ ↦ inv_mul_eq_div _ _
  have hy : ∑ μ, (phiF D w μ)⁻¹ * ‖y μ‖ ^ 2 = ∑ μ, phiF D w μ * ‖fibreAmp D w d b μ‖ ^ 2 := by
    refine sum_congr rfl fun μ _ ↦ ?_
    have := (hφ μ).ne'
    simp only [y, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφ μ).le]
    field_simp
  conv_rhs => rw [VF_eq_inv_mul_weightedWedgeNormSq, hb, weightedWedgeNormSq_add_smul_right,
    weightedWedgeNormSq_mul_eq_sum (fun μ ↦ (phiF D w μ)⁻¹), RCLike.ofReal_eq_complex_ofReal,
    hdy, norm_zero, hd, hy]
  have := hS.ne'
  field_simp
  ring

/-- `a_*(l) = Δ(l)⁻¹ v(l) + α(l) ∂(l)`. -/
theorem fibreMinimiser_eq (l : ι) :
    fibreMinimiser D w d b u l0 l = (nsq (D l) : ℂ)⁻¹ • fibreDual D w d b l +
      (if l = l0 then fibreTau D w d b / (u l0 : ℂ) else 0) • D l := by
  ext μ
  simp only [fibreMinimiser, fibreDual, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The energy of the minimiser** (Supplement `S-lem:alias-summability`(ii), the proof of
upstream's `fibre_min`): `F(a_*) = Σ_l |v(l)|²/Δ(l) = Σ_μ φ_μ |λ̂_μ|²`, the wedge norm not seeing
the multiples `α(l) ∂(l)` of `∂(l)`. -/
theorem Fq_fibreMinimiser_eq (hΔ : ∀ l, 0 < nsq (D l)) (hφ : ∀ μ, 0 < phiF D w μ)
    (hS : 0 < SF D w d) (hwd : ∀ l μ, w l μ * D l μ = (u l : ℂ) * d μ) :
    Fq D (fibreMinimiser D w d b u l0) = ∑ μ, phiF D w μ * ‖fibreAmp D w d b μ‖ ^ 2 := by
  rw [← sum_nsq_fibreDual_div, Fq_eq_sum_wedgeNormSq]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [fibreMinimiser_eq, wedgeNormSq_add_smul_right, wedgeNormSq_smul_right,
    wedgeNormSq_eq_nsq_mul_nsq (ip_fibreDual hφ hS hwd l), norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (nsq_nonneg _)]
  have := (hΔ l).ne'
  field_simp

/-- **The value of the minimiser** (Core `prop:momentum-space`(iv), Supplement
`S-lem:alias-summability`(ii)): `F(a_*) = V`. -/
theorem Fq_fibreMinimiser (hΔ : ∀ l, 0 < nsq (D l)) (hφ : ∀ μ, 0 < phiF D w μ)
    (hS : 0 < SF D w d) (hwd : ∀ l μ, w l μ * D l μ = (u l : ℂ) * d μ) :
    Fq D (fibreMinimiser D w d b u l0) = VF D w d b := by
  rw [Fq_fibreMinimiser_eq l0 hΔ hφ hS hwd, sum_phiF_mul_norm_fibreAmp_sq hφ hS]

/-- **The minimiser minimises** `F(a) = ½ Σ_l Σ_{μν} |∂_μ(l) a_ν(l) - ∂_ν(l) a_μ(l)|²` among the
admissible families (the dual-vector argument of upstream's `fibre_min`): with
`v(l) = \overline{w(l)} λ̂ ⊥ ∂(l)`, `F(a_*) = Σ_l |v(l)|²/Δ(l) = Σ_μ φ_μ |λ̂_μ|² ≤ F(a)`. -/
theorem Fq_fibreMinimiser_le (hΔ : ∀ l, 0 < nsq (D l)) (hφ : ∀ μ, 0 < phiF D w μ)
    (hS : 0 < SF D w d) (hwd : ∀ l μ, w l μ * D l μ = (u l : ℂ) * d μ) (a : ι → Fin 4 → ℂ)
    (ha : Adm w b a) : Fq D (fibreMinimiser D w d b u l0) ≤ Fq D a := by
  set c := fibreAmp D w d b
  set Q : ℝ := ∑ μ, phiF D w μ * ‖c μ‖ ^ 2
  -- `λ̂^* b = Q`
  have hcb : ip c b = (Q : ℂ) := by
    have e : ip c b = ∑ μ, (phiF D w μ : ℂ) * (starRingEnd ℂ (c μ) * c μ) +
        fibreTau D w d b * starRingEnd ℂ (ip d c) := by
      unfold ip
      simp only [map_sum, map_mul, Complex.conj_conj, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun μ _ ↦ ?_
      conv_lhs => rw [eq_phiF_mul_fibreAmp_add (d := d) (b := b) hφ μ]
      ring
    rw [e, ip_fibreAmp hφ hS, map_zero, mul_zero, add_zero]
    simp only [Q]
    push_cast
    exact sum_congr rfl fun μ _ ↦ by rw [Complex.conj_mul']
  -- `Σ_l v(l)^* a(l) = λ̂^* b`
  have hsum1 : ∑ l, ip (fibreDual D w d b l) (a l) = ip c b := by
    unfold ip
    simp only [fibreDual, map_mul, Complex.conj_conj]
    rw [sum_comm]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [← ha μ, mul_sum]
    exact sum_congr rfl fun l _ ↦ by ring
  rw [Fq_fibreMinimiser_eq l0 hΔ hφ hS hwd, Fq_eq]
  calc Q = 2 * (ip c b).re - Q := by rw [hcb, Complex.ofReal_re]; ring
    _ = ∑ l, (2 * (ip (fibreDual D w d b l) (a l)).re -
          nsq (fibreDual D w d b l) / nsq (D l)) := by
        rw [sum_sub_distrib, ← mul_sum, ← Complex.re_sum, hsum1, sum_nsq_fibreDual_div]
    _ ≤ _ := sum_le_sum fun l _ ↦ key (D l) (a l) _ (hΔ l) (ip_fibreDual hφ hS hwd l)

omit [DecidableEq ι] in
/-- **The minimum on a fibre** (Core `prop:momentum-space`(iv); upstream's `fibre_min` as a least
element): `V = ½ Σ_{μν} |∂¹_μ b_ν - ∂¹_ν b_μ|² / (S φ_μ φ_ν)` (`VF`) is the least value of `F` on
the admissible families.  The attainment needs `u(l₀) ≠ 0`. -/
theorem isLeast_Fq (hΔ : ∀ l, 0 < nsq (D l)) (hφ : ∀ μ, 0 < phiF D w μ) (hS : 0 < SF D w d)
    (hwd : ∀ l μ, w l μ * D l μ = (u l : ℂ) * d μ) (hu0 : u l0 ≠ 0) :
    IsLeast (Fq D '' {a | Adm w b a}) (VF D w d b) := by
  classical
  obtain ⟨hle, a, ha, hval⟩ := fibre_min D w d b u hΔ hφ hS hwd l0 hu0
  exact ⟨⟨a, ha, hval⟩, by rintro _ ⟨a, ha, rfl⟩; exact hle a ha⟩

end Minimiser

end CoreLean.MomentumMinimal

namespace CoreLean.WilsonLoop

open MomentumMinimal

/-! ### The fibre of a momentum -/

section Fibre

variable (r : ℕ) (p : Fin 4 → ℝ)

/-- **The average of a family of amplitudes at the aliases of `p`** (Core
`prop:momentum-space`(iv)):
`Σ_l u_k(p + l) v_μ(p + l) a_μ(l)` over the aliases `l = 2πm`, `m ∈ box r`, of `p`, for
`L^k = 2r + 1`: the amplitude of `Q_k A` for `A = Σ_l a(l) e^{i(p+l)·x}`. -/
def fibreAverage (a : (Fin 4 → ℤ) → Fin 4 → ℂ) (μ : Fin 4) : ℂ :=
  ∑ m ∈ box r, (uk (2 * r + 1) (shift p m) : ℂ) * vs (2 * r + 1) (shift p m μ) * a m μ

/-- **The energy of a family of amplitudes at the aliases of `p`** (Core `prop:momentum-space`(iv)):
`F(a) = ½ Σ_l Σ_{μν} |∂_μ(p + l) a_ν(l) - ∂_ν(p + l) a_μ(l)|² = Σ_l ‖∂(p + l) ∧ a(l)‖²` over the
aliases `l = 2πm`, `m ∈ box r`, of `p`, for `L^k = 2r + 1` (`wedgeNormSq`): `⟨∂A, ∂A⟩` per unit
volume for `A = Σ_l a(l) e^{i(p+l)·x}`. -/
def fibreEnergy (a : (Fin 4 → ℤ) → Fin 4 → ℂ) : ℝ :=
  ∑ m ∈ box r, wedgeNormSq (dsym (2 * r + 1) (shift p m)) (a m)

/-- The difference symbols `∂(p + l)` at the aliases `l = 2πm`, `m ∈ box r`, of `p`: the symbols
`D` of the fibre of `p` as an abstract fibre of `MomentumMinimal`. -/
def aliasDsym (l : box r) : Fin 4 → ℂ :=
  dsym (2 * r + 1) (shift p l)

/-- The weights `w_μ(p + l) = u_k(p + l) v_μ(p + l)` at the aliases `l = 2πm`, `m ∈ box r`, of `p`:
the weights `w` of the fibre of `p` as an abstract fibre of `MomentumMinimal`. -/
def aliasWeight (l : box r) (μ : Fin 4) : ℂ :=
  (uk (2 * r + 1) (shift p l) : ℂ) * vs (2 * r + 1) (shift p l μ)

variable {r p}

/-- The average depends only on the amplitudes at the aliases `m ∈ box r`. -/
theorem fibreAverage_congr {a a' : (Fin 4 → ℤ) → Fin 4 → ℂ} (h : ∀ m ∈ box r, a m = a' m) :
    fibreAverage r p a = fibreAverage r p a' := by
  ext μ
  exact sum_congr rfl fun m hm ↦ by rw [h m hm]

/-- The energy depends only on the amplitudes at the aliases `m ∈ box r`. -/
theorem fibreEnergy_congr {a a' : (Fin 4 → ℤ) → Fin 4 → ℂ} (h : ∀ m ∈ box r, a m = a' m) :
    fibreEnergy r p a = fibreEnergy r p a' :=
  sum_congr rfl fun m hm ↦ by rw [h m hm]

/-- The average as the sum `Σ_l w(l) a(l)` of the abstract fibre (`MomentumMinimal.Adm`). -/
theorem fibreAverage_eq_sum (a : (Fin 4 → ℤ) → Fin 4 → ℂ) (μ : Fin 4) :
    fibreAverage r p a μ = ∑ l : box r, aliasWeight r p l μ * a l μ := by
  rw [fibreAverage, ← sum_coe_sort]
  rfl

/-- The energy as the energy `F(a)` of the abstract fibre (`MomentumMinimal.Fq`). -/
theorem fibreEnergy_eq_Fq (a : (Fin 4 → ℤ) → Fin 4 → ℂ) :
    fibreEnergy r p a = Fq (aliasDsym r p) fun l ↦ a l := by
  rw [fibreEnergy, Fq_eq_sum_wedgeNormSq, ← sum_coe_sort]
  rfl

/-- `|∂(p + l)|² = Δ(p + l)`. -/
theorem nsq_aliasDsym (l : box r) : nsq (aliasDsym r p l) = Del (2 * r + 1) (shift p l) :=
  nsq_dsym _ (by omega) _

/-- The `φ_μ` of the fibre of `p` is upstream's `φ_μ(p)` (`MomentumSymbols.phi`). -/
theorem phiF_aliasDsym_aliasWeight (μ : Fin 4) :
    phiF (aliasDsym r p) (aliasWeight r p) μ = phi r μ p := by
  rw [phiF, phi, ← sum_coe_sort (box r)]
  refine sum_congr rfl fun l _ ↦ ?_
  simp only [nsq_aliasDsym, aliasWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs]

/-- `w_μ(p + l) ∂_μ(p + l) = u_k(p + l) ∂¹_μ(p)` (`MomentumSymbols.vs_mul_diff_shift`). -/
theorem aliasWeight_mul_aliasDsym (l : box r) (μ : Fin 4) :
    aliasWeight r p l μ * aliasDsym r p l μ = (uk (2 * r + 1) (shift p l) : ℂ) * d1sym p μ := by
  rw [aliasWeight, aliasDsym, dsym, d1sym, mul_assoc]
  exact congrArg _ (vs_mul_diff_shift _ (by omega) _ _)

/-- `τ` of the fibre of `p` is `σ` of `S-lem:alias-summability`(ii) (`aliasSigma`). -/
theorem fibreTau_alias (c : Fin 4 → ℂ) :
    fibreTau (aliasDsym r p) (aliasWeight r p) (d1sym p) c = aliasSigma r p c := by
  simp only [fibreTau, SF, aliasSigma, phiF_aliasDsym_aliasWeight]

/-- `λ̂` of the fibre of `p` is that of `S-lem:alias-summability`(ii) (`aliasAmplitude`). -/
theorem fibreAmp_alias (c : Fin 4 → ℂ) :
    fibreAmp (aliasDsym r p) (aliasWeight r p) (d1sym p) c = aliasAmplitude r p c := by
  ext μ
  simp only [fibreAmp, aliasAmplitude, fibreTau_alias, phiF_aliasDsym_aliasWeight]

/-- **The minimiser of `S-lem:alias-summability`(ii) is the minimiser of the fibre of `p`**:
`â_*(l) = a_*(l)` (`MomentumMinimal.fibreMinimiser`) for the fibre of `p` with `l₀ = 0`. -/
theorem aliasMinimiser_eq_fibreMinimiser (c : Fin 4 → ℂ) {m : Fin 4 → ℤ} (hm : m ∈ box r) :
    aliasMinimiser r p c m = fibreMinimiser (aliasDsym r p) (aliasWeight r p) (d1sym p) c
      (fun l ↦ uk (2 * r + 1) (shift p l)) ⟨0, zero_mem_box r⟩ ⟨m, hm⟩ := by
  ext μ
  simp only [aliasMinimiser, fibreMinimiser, fibreAmp_alias, fibreTau_alias, nsq_aliasDsym,
    Subtype.mk.injEq, shift_zero, aliasWeight, map_mul, Complex.conj_ofReal]
  rfl

variable (r) in
/-- `Δ(p + l) > 0` at the aliases of `p ∈ [-π, π]^4 \ {0}` (`Del_shift_pos`): the hypothesis `hΔ`
of `MomentumMinimal.fibre_min` for the fibre of `p`. -/
theorem nsq_aliasDsym_pos (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0) (l : box r) :
    0 < nsq (aliasDsym r p l) := by
  rw [nsq_aliasDsym]
  exact Del_shift_pos r hp hp0 l.2

variable (r) in
/-- `φ_μ > 0` for the fibre of `p ∈ [-π, π]^4 \ {0}` (`phi_pos`): the hypothesis `hφ` of
`MomentumMinimal.fibre_min`. -/
theorem phiF_aliasDsym_aliasWeight_pos (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0) (μ : Fin 4) :
    0 < phiF (aliasDsym r p) (aliasWeight r p) μ := by
  rw [phiF_aliasDsym_aliasWeight]
  exact phi_pos r μ hp hp0

variable (r) in
/-- `S = Σ_λ |∂¹_λ(p)|²/φ_λ > 0` for the fibre of `p ∈ [-π, π]^4 \ {0}`: the hypothesis `hS` of
`MomentumMinimal.fibre_min`. -/
theorem SF_aliasDsym_aliasWeight_pos (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0) :
    0 < SF (aliasDsym r p) (aliasWeight r p) (d1sym p) := by
  obtain ⟨ν, hν⟩ : ∃ ν, d1sym p ν ≠ 0 := by
    by_contra! h
    have := Del0_pos hp hp0
    rw [← nsq_d1sym] at this
    simp [nsq, h] at this
  have hφ := phiF_aliasDsym_aliasWeight_pos r hp hp0
  exact sum_pos' (fun μ _ ↦ div_nonneg (sq_nonneg _) (hφ μ).le)
    ⟨ν, mem_univ _, div_pos (by positivity) (hφ ν)⟩

variable (r) in
/-- `u_k(p) ≠ 0` for `p ∈ [-π, π]^4` (`uk_ne_zero`), at the alias `l₀ = 0` of `p`: the hypothesis
`hu0` of `MomentumMinimal.fibre_min` for the fibre of `p`. -/
theorem uk_shift_zero_ne_zero (hp : ∀ μ, |p μ| ≤ Real.pi) : uk (2 * r + 1) (shift p 0) ≠ 0 := by
  rw [shift_zero]
  exact uk_ne_zero (by omega) hp

variable (r) in
/-- **The minimum on the fibre of `p`** (Core `prop:momentum-space`(iv), `eq:minimal-form` on one
fibre; upstream's `fibre_minimum` as a least element): for `p ∈ [-π, π]^4`, the least energy
`F(a)` of the families `a` of amplitudes at the aliases `l ∈ box r` of `p` with the average `b` is
`½ Σ_{μν} σ_{μν}(p) |∂¹_μ(p) b_ν - ∂¹_ν(p) b_μ|²`, the weighted wedge norm of `∂¹(p)` and `b`.
At `p = 0` both are zero (`∂¹(0) = 0`; Core: "for `p' = 0` the infimum is zero"), attained at
`a(0) = b` and `a(l) = 0` otherwise. -/
theorem isLeast_Fq_aliasDsym (hp : ∀ μ, |p μ| ≤ Real.pi) (b : Fin 4 → ℂ) :
    IsLeast (Fq (aliasDsym r p) '' {a | Adm (aliasWeight r p) b a})
      (weightedWedgeNormSq (fun μ ν ↦ sigma r μ ν p) (d1sym p) b) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · have hd : d1sym 0 = 0 := funext fun μ ↦ by simp [d1sym]
    have hD : aliasDsym r 0 ⟨0, zero_mem_box r⟩ = 0 := funext fun μ ↦ by
      simp [aliasDsym, shift_zero, dsym]
    rw [hd, weightedWedgeNormSq_zero_left]
    refine ⟨⟨fun l ↦ if l = ⟨0, zero_mem_box r⟩ then b else 0, fun μ ↦ ?_, ?_⟩, ?_⟩
    · rw [sum_eq_single ⟨0, zero_mem_box r⟩ (fun l _ hl ↦ by simp [hl]) (by simp)]
      simp [aliasWeight, shift_zero, uk, uf, vs]
    · rw [Fq_eq_sum_wedgeNormSq]
      refine sum_eq_zero fun l _ ↦ ?_
      split_ifs with hl
      · rw [hl, hD, wedgeNormSq_zero_left]
      · exact wedgeNormSq_zero_right _
    · rintro _ ⟨a, -, rfl⟩
      rw [Fq_eq_sum_wedgeNormSq]
      exact sum_nonneg fun l _ ↦ wedgeNormSq_nonneg _ _
  · obtain ⟨hle, a, ha, hval⟩ := fibre_minimum r hp hp0 b
    -- `Fq`, `Adm`, `aliasDsym`, `aliasWeight` and `weightedWedgeNormSq` unfold to upstream's sums
    exact ⟨⟨a, ha, hval⟩, by rintro _ ⟨a, ha, rfl⟩; exact hle a ha⟩

variable (r) in
/-- **The value `V` of the fibre of `p`** (the proof of Core `prop:momentum-space`(iv), with
`σ_{μν} = (S φ_μ φ_ν)⁻¹`): `V = ½ Σ_{μν} σ_{μν}(p) |∂¹_μ(p) b_ν - ∂¹_ν(p) b_μ|²` for
`p ∈ [-π, π]^4 \ {0}`.  Both are the least energy (`MomentumMinimal.isLeast_Fq`,
`isLeast_Fq_aliasDsym`). -/
theorem VF_aliasDsym_aliasWeight (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0) (b : Fin 4 → ℂ) :
    VF (aliasDsym r p) (aliasWeight r p) (d1sym p) b =
      weightedWedgeNormSq (fun μ ν ↦ sigma r μ ν p) (d1sym p) b :=
  (isLeast_Fq (u := fun l : box r ↦ uk (2 * r + 1) (shift p l)) ⟨0, zero_mem_box r⟩
    (nsq_aliasDsym_pos r hp hp0) (phiF_aliasDsym_aliasWeight_pos r hp hp0)
    (SF_aliasDsym_aliasWeight_pos r hp hp0) aliasWeight_mul_aliasDsym
    (uk_shift_zero_ne_zero r hp)).unique (isLeast_Fq_aliasDsym r hp b)

variable (r p) in
/-- The energies of the families of amplitudes at the aliases of `p` with the average `b` are
those of the abstract fibre of `p` (`fibreEnergy_eq_Fq`, `fibreAverage_eq_sum`): a family on
`box r` extends by zero. -/
theorem fibreEnergy_image_fibreAverage (b : Fin 4 → ℂ) :
    fibreEnergy r p '' {a | fibreAverage r p a = b} =
      Fq (aliasDsym r p) '' {a | Adm (aliasWeight r p) b a} := by
  classical
  ext x
  constructor
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨fun l ↦ a l, fun μ ↦ (fibreAverage_eq_sum a μ).symm, (fibreEnergy_eq_Fq a).symm⟩
  · rintro ⟨a, ha, rfl⟩
    set a' : (Fin 4 → ℤ) → Fin 4 → ℂ := fun m ↦ if h : m ∈ box r then a ⟨m, h⟩ else 0
    have h : (fun l : box r ↦ a' l) = a := funext fun l ↦ by simp [a', l.2]
    refine ⟨a', funext fun μ ↦ ?_, by rw [fibreEnergy_eq_Fq, h]⟩
    rw [fibreAverage_eq_sum, ← ha μ, ← h]

variable (r p) in
/-- The minimal form is real: `star c ⬝ᵥ Δ̂_k(p) c` is the real number `Δ̂_k(p)[c]`
(`minimalSymbol_form`). -/
theorem ofReal_re_minimalSymbol_form (c : Fin 4 → ℂ) :
    (((star c ⬝ᵥ (minimalSymbol r p *ᵥ c)).re : ℝ) : ℂ) = star c ⬝ᵥ (minimalSymbol r p *ᵥ c) := by
  rw [minimalSymbol_form, Complex.ofReal_re]

variable (r) in
/-- **The minimal form is the least energy** (Core `prop:momentum-space`(iv), `eq:minimal-form` on
one fibre): for `p ∈ [-π, π]^4`, `½ Σ_{μν} σ_{μν}(p) |∂¹_μ(p) c_ν - ∂¹_ν(p) c_μ|²` is the least
energy `F(a)` of the families `a` of amplitudes at the aliases of `p` with the average `c`
(`isLeast_Fq_aliasDsym`).  For `p ≠ 0` it is attained at the minimiser `aliasMinimiser r p c`
(`fibreAverage_aliasMinimiser`, `fibreEnergy_aliasMinimiser_eq_weightedWedgeNormSq`). -/
theorem isLeast_fibreEnergy_weightedWedgeNormSq (hp : ∀ μ, |p μ| ≤ Real.pi) (c : Fin 4 → ℂ) :
    IsLeast (fibreEnergy r p '' {a | fibreAverage r p a = c})
      (weightedWedgeNormSq (fun μ ν ↦ sigma r μ ν p) (d1sym p) c) := by
  rw [fibreEnergy_image_fibreAverage]
  exact isLeast_Fq_aliasDsym r hp c

variable (r) in
/-- **The minimal form is the least energy**, in the form `Δ̂_k(p)[c]`
(`isLeast_fibreEnergy_weightedWedgeNormSq`, `re_minimalSymbol_form`). -/
theorem isLeast_fibreEnergy (hp : ∀ μ, |p μ| ≤ Real.pi) (c : Fin 4 → ℂ) :
    IsLeast (fibreEnergy r p '' {a | fibreAverage r p a = c})
      (star c ⬝ᵥ (minimalSymbol r p *ᵥ c)).re := by
  rw [re_minimalSymbol_form]
  exact isLeast_fibreEnergy_weightedWedgeNormSq r hp c

variable (r) in
/-- **The minimal form is at most the energy** (Core `prop:momentum-space`(iv), upstream's
`fibre_minimum`): `½ Σ_{μν} σ_{μν}(p) |∂¹_μ(p) b_ν - ∂¹_ν(p) b_μ|² ≤ F(a)` for every family `a` of
amplitudes at the aliases of `p ∈ [-π, π]^4` with the average `b`. -/
theorem weightedWedgeNormSq_le_fibreEnergy (hp : ∀ μ, |p μ| ≤ Real.pi)
    (a : (Fin 4 → ℤ) → Fin 4 → ℂ) :
    weightedWedgeNormSq (fun μ ν ↦ sigma r μ ν p) (d1sym p) (fibreAverage r p a) ≤
      fibreEnergy r p a :=
  (isLeast_fibreEnergy_weightedWedgeNormSq r hp _).2 ⟨a, rfl, rfl⟩

variable (r) in
/-- **The minimal form is at most the energy**, in the form `Δ̂_k(p)[b] ≤ F(a)`
(`weightedWedgeNormSq_le_fibreEnergy`, `re_minimalSymbol_form`). -/
theorem re_minimalSymbol_form_le_fibreEnergy (hp : ∀ μ, |p μ| ≤ Real.pi)
    (a : (Fin 4 → ℤ) → Fin 4 → ℂ) :
    (star (fibreAverage r p a) ⬝ᵥ (minimalSymbol r p *ᵥ fibreAverage r p a)).re ≤
      fibreEnergy r p a := by
  rw [re_minimalSymbol_form]
  exact weightedWedgeNormSq_le_fibreEnergy r hp a

variable (r) in
/-- **The minimiser has the average `b`** (the proof of Supplement `S-lem:alias-summability`(ii)):
`Σ_l u_k(p + l) v_μ(p + l) â_{*,μ}(l) = c_μ`, i.e. `Q_k A_* = c e^{ip·y}`, for
`p ∈ [-π, π]^4 \ {0}`. -/
theorem fibreAverage_aliasMinimiser (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0) (c : Fin 4 → ℂ) :
    fibreAverage r p (aliasMinimiser r p c) = c := by
  have h := adm_fibreMinimiser (D := aliasDsym r p) (w := aliasWeight r p)
    (u := fun l : box r ↦ uk (2 * r + 1) (shift p l)) (b := c) ⟨0, zero_mem_box r⟩
    (nsq_aliasDsym_pos r hp hp0) (phiF_aliasDsym_aliasWeight_pos r hp hp0)
    aliasWeight_mul_aliasDsym (uk_shift_zero_ne_zero r hp)
  ext μ
  rw [fibreAverage_eq_sum, ← h μ]
  exact sum_congr rfl fun l _ ↦ by rw [aliasMinimiser_eq_fibreMinimiser c l.2]

variable (r) in
/-- **The minimiser has the energy `½ Σ_{μν} σ_{μν}(p) |∂¹_μ(p) c_ν - ∂¹_ν(p) c_μ|²`** (Core
`prop:momentum-space`(iv), the proof of Supplement `S-lem:alias-summability`(ii)) for
`p ∈ [-π, π]^4 \ {0}`: `F(â_*) = V` (`MomentumMinimal.Fq_fibreMinimiser`,
`VF_aliasDsym_aliasWeight`).  With `fibreAverage_aliasMinimiser` and
`weightedWedgeNormSq_le_fibreEnergy`, `â_*` is the minimiser of upstream's `fibre_minimum`. -/
theorem fibreEnergy_aliasMinimiser_eq_weightedWedgeNormSq (hp : ∀ μ, |p μ| ≤ Real.pi)
    (hp0 : p ≠ 0) (c : Fin 4 → ℂ) :
    fibreEnergy r p (aliasMinimiser r p c) =
      weightedWedgeNormSq (fun μ ν ↦ sigma r μ ν p) (d1sym p) c := by
  rw [fibreEnergy_eq_Fq, ← VF_aliasDsym_aliasWeight r hp hp0,
    ← Fq_fibreMinimiser (u := fun l : box r ↦ uk (2 * r + 1) (shift p l)) ⟨0, zero_mem_box r⟩
      (nsq_aliasDsym_pos r hp hp0) (phiF_aliasDsym_aliasWeight_pos r hp hp0)
      (SF_aliasDsym_aliasWeight_pos r hp hp0) aliasWeight_mul_aliasDsym]
  exact congrArg _ (funext fun l ↦ aliasMinimiser_eq_fibreMinimiser c l.2)

variable (r) in
/-- **The minimiser has the energy `Δ̂_k(p)[c]`**
(`fibreEnergy_aliasMinimiser_eq_weightedWedgeNormSq`, `re_minimalSymbol_form`). -/
theorem fibreEnergy_aliasMinimiser (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0) (c : Fin 4 → ℂ) :
    fibreEnergy r p (aliasMinimiser r p c) = (star c ⬝ᵥ (minimalSymbol r p *ᵥ c)).re := by
  rw [re_minimalSymbol_form]
  exact fibreEnergy_aliasMinimiser_eq_weightedWedgeNormSq r hp hp0 c

end Fibre

end CoreLean.WilsonLoop
