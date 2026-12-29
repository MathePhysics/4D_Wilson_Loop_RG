module

public import CoreLean.WilsonLoop.Core.LevelSums
public import CoreLean.WilsonLoop.Core.MomentumScales

/-!
# The forms of the levels on the field of a plane wave, read at its aliases

Supplement `S-prop:one-loop-window`, Step 2, reads the polarisations of the functionals of the
levels on the fields `V_i = a_i Q_i H_k B` of the levels which a plane wave `B = c e^{ip·y}` of
`T^{(k)}` induces (`levelField`), with the forms `R_i(V_i)` of their symbols
(`S-eq:level-form-symbol`, `symbolForm`), and lets the torus grow: "as `m → ∞` these sums converge
to the alias sums of the symbols".  The field `V_i` lives on the finitely many momenta of `T^{(i)}`
of the aliases `p + 2πm`, `m ∈ box r`, `2r + 1 = L^k`, which do not depend on the torus: the
momentum of the label of the alias is `a_i(p + 2πm)` reduced into `(-π, π]^4`
(`reducedAliasMomentum`).
So `|T^{(k)}|⁻¹ R_i(V_i)` is a fixed finite combination of the values of the symbol at these
momenta, with coefficients quadratic in `c` and independent of the torus; it is bounded by the
largest of these values (`exists_norm_inv_cellNum_pow_mul_symbolForm_levelField_le`), and symbols
which converge at the aliases give forms which converge, uniformly on the amplitudes of norm one
(`exists_tendsto_inv_cellNum_pow_mul_symbolForm_levelField_sub_le`).

## Main definitions

* `CoreLean.WilsonLoop.reducedAliasMomentum s p m`: `(2s + 1)⁻¹(p + 2πm)` reduced into
  `(-π, π]^4`.
* `CoreLean.WilsonLoop.levelAliasFactor L k i p m`, `levelAliasAmplitude L k i p m`: the amplitude
  `c ↦ a_i u_i v^{(i)}_μ â_{*,μ}(m)` of the alias `m` in the field of the level `i`, a linear map
  of `c`.

## Main statements

* `reducedAliasMomentum_shift`, `reducedAliasMomentum_eq_aliasMomentum`: periodicity in `p`, and
  no reduction for the aliases of the box.
* `momentum_aliasLabel_eq_reducedAliasMomentum`: the momentum of the label of any alias `p + 2πm`
  on `(ℤ/(2s + 1)K)^4` is `reducedAliasMomentum s p m`.
* `levelField_eq_sum`: the field of a level is `|T^{(i)}|` times the sum of the amplitudes of the
  aliases with the same label.
* `exists_sum_sqrt_nsq_levelAliasAmplitude_le`: the amplitudes of the aliases are at most a
  constant times `|c|`, the constant depending on `L`, `k`, `i`, `p` only.
* `norm_inv_cellNum_pow_mul_symbolForm_levelField_le`:
  `||T^{(k)}|⁻¹ R(V_i)| ≤ L^{4(k-i)} δ (Σ_m |w_m|)²` for a symbol of norm at most `δ` at the
  labels of the aliases.
* `exists_norm_inv_cellNum_pow_mul_symbolForm_levelField_le`: the same, uniformly in the torus,
  for the symbols which are functions of the momenta.
* `exists_tendsto_inv_cellNum_pow_mul_symbolForm_levelField_sub_le`: symbols which converge at the
  momenta of the aliases give forms which converge, uniformly in the torus and on the amplitudes.

## References

* Supplement `S-prop:one-loop-window` (Step 2), `S-lem:level-sums` (`S-eq:level-form-symbol`),
  `S-lem:infinite-volume`.
-/

@[expose] public section

open Filter Finset Matrix CoreLean.MomentumSymbols CoreLean.MomentumMinimal
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The momenta of the aliases -/

/-- **The momentum of the alias `p + 2πm` on a lattice `2s + 1` times finer, reduced into
`(-π, π]^4`**: `(2s + 1)⁻¹(p + 2πm)` (`MomentumSymbols.aliasMomentum`) reduced componentwise
modulo `2π`.  For the aliases `m ∈ box s` and `p ∈ (-π, π]^4` no reduction is needed
(`reducedAliasMomentum_eq_aliasMomentum`; the momentum of `S-lem:level-sums`,
`momentum_aliasLabel`); for the aliases of a larger box, as those of the
field of a level below `T^{(k)}`, it is the momentum `θ(l)` of the proof of Supplement
`S-lem:level-sums`, `a_i(p + l)` reduced, which does not depend on the torus
(`Scales.momentum_aliasLabel_eq_reducedAliasMomentum`). -/
def reducedAliasMomentum (s : ℕ) (p : Fin 4 → ℝ) (m : Fin 4 → ℤ) : Fin 4 → ℝ :=
  fun μ ↦ toIocMod Real.two_pi_pos (-Real.pi) (aliasMomentum s p m μ)

/-- **The reduced momenta of the aliases are periodic in `p`**: the aliases of `p + 2πe` are those
of `p`, relabelled, `θ_{p+2πe}(l) = θ_p(e + l)` (`shift_add`). -/
theorem reducedAliasMomentum_shift (s : ℕ) (p : Fin 4 → ℝ) (e l : Fin 4 → ℤ) :
    reducedAliasMomentum s (shift p e) l = reducedAliasMomentum s p (e + l) := by
  funext μ
  rw [reducedAliasMomentum, reducedAliasMomentum, aliasMomentum_apply, aliasMomentum_apply,
    shift_add]

/-- **For the aliases of the box, no reduction is needed**: for `p ∈ (-π, π]^4` and `m ∈ box s`,
`(2s + 1)⁻¹(p + 2πm)` lies in `(-π, π]^4`. -/
theorem reducedAliasMomentum_eq_aliasMomentum {s : ℕ} {p : Fin 4 → ℝ}
    (hp : ∀ μ, p μ ∈ Set.Ioc (-Real.pi) Real.pi) {m : Fin 4 → ℤ} (hm : m ∈ box s) :
    reducedAliasMomentum s p m = aliasMomentum s p m := by
  funext μ
  refine (toIocMod_eq_self _).2 ?_
  have hm' := Fintype.mem_piFinset.1 hm μ
  rw [mem_Icc] at hm'
  have h₁ : -(s : ℝ) ≤ m μ := by exact_mod_cast hm'.1
  have h₂ : (m μ : ℝ) ≤ s := by exact_mod_cast hm'.2
  have hN : (0 : ℝ) < ((2 * s + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨hp₁, hp₂⟩ := hp μ
  rw [aliasMomentum_apply, shift, Set.mem_Ioc, show -Real.pi + 2 * Real.pi = Real.pi by ring,
    ← div_eq_inv_mul, lt_div_iff₀ hN, div_le_iff₀ hN]
  push_cast
  constructor <;> nlinarith [Real.pi_pos]

/-- **The momentum of the label of an alias** (the proof of Supplement `S-lem:level-sums`: "`θ(l)`
is `a_j(p + l)` reduced componentwise into `[-π, π)` by multiples of `2π`", here into `(-π, π]`):
on `(ℤ/K')^4`, `K' = (2s + 1) K`, the label `aliasLabel K' q m` of any alias `p + 2πm` of the
momentum `p` of `q ∈ (ℤ/K)^4` has the momentum `reducedAliasMomentum s p m` (for `m ∈ box s`,
`momentum_aliasLabel`). -/
theorem momentum_aliasLabel_eq_reducedAliasMomentum {s K K' : ℕ} [NeZero K] [NeZero K']
    (hK : (2 * s + 1) * K = K') (q : Site K) (m : Fin 4 → ℤ) :
    momentum (aliasLabel K' q m) = reducedAliasMomentum s (momentum q) m := by
  have hK₀ : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  have ha : (K : ℝ) / K' = ((2 * s + 1 : ℕ) : ℝ)⁻¹ := by
    rw [← hK, Nat.cast_mul, div_mul_cancel_right₀ hK₀]
  funext μ
  obtain ⟨t, ht⟩ := exists_momentum_aliasLabel_eq (K' := K') q m μ
  refine ((toIocMod_eq_iff _).2 ⟨?_, -t, ?_⟩).symm
  · rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
    exact momentum_mem_Ioc _ μ
  · rw [ht, neg_smul, zsmul_eq_mul, aliasMomentum_apply, ← ha]
    ring

/-- **The momenta of the aliases of a level do not depend on the torus**: on the lattice `T^{(i)}`
of scales `S`, `i ≤ k ≤ m_𝕋 + k_𝕋`, the label of the alias `p + 2πm` of the momentum `p` of a
label of `T^{(k)}` has the momentum `reducedAliasMomentum r p m`, `2r + 1 = L^{k-i}`. -/
theorem Scales.momentum_aliasLabel_eq_reducedAliasMomentum (S : Scales) {i k : ℕ} (hi : i ≤ k)
    (hk : k ≤ S.mT + S.k) (q : Site (S.cellNum k)) (m : Fin 4 → ℤ) :
    momentum (aliasLabel (S.cellNum i) q m) =
      reducedAliasMomentum (Blocks.half S.L (k - i)) (momentum q) m :=
  CoreLean.WilsonLoop.momentum_aliasLabel_eq_reducedAliasMomentum
    (by rw [Blocks.two_half_add_one S.odd_L, S.L_pow_sub_mul_cellNum hi hk]) q m

/-! ### The amplitudes of the aliases -/

/-- **The factor of the alias `p + 2πm` in the field of the level `i`** (Supplement
`S-lem:level-sums`, `V_i = a_i Q_i H_k B`): `a_i u_i(a_i(p + 2πm)) v^{(i)}_μ(a_i(p + 2πm))`,
`a_i = L^{-(k-i)}`, with the symbols `u_i`, `v^{(i)}` of the average `Q_i`. -/
def levelAliasFactor (L k i : ℕ) (p : Fin 4 → ℝ) (m : Fin 4 → ℤ) : Fin 4 → ℂ := fun μ ↦
  (((L : ℝ) ^ (k - i))⁻¹ * uk (L ^ i) (((L : ℝ) ^ (k - i))⁻¹ • shift p m) : ℝ) *
    vs (L ^ i) (((L : ℝ) ^ (k - i))⁻¹ * shift p m μ)

/-- **The amplitude of the alias `p + 2πm` in the field of the level `i`**, as a linear map of
the amplitude `c` of the plane wave (Supplement `S-lem:level-sums`, `V_i = a_i Q_i H_k B`):
`c ↦ a_i u_i(a_i(p + 2πm)) v^{(i)}_μ(a_i(p + 2πm)) â_{*,μ}(m)` (`levelAliasFactor`), with the
amplitudes `â_*` of the minimiser for `2r + 1 = L^k` (`aliasMinimiserLinearMap`).  It depends on
the blocking factor `L`, the levels and the momentum `p`, not on the torus. -/
def levelAliasAmplitude (L k i : ℕ) (p : Fin 4 → ℝ) (m : Fin 4 → ℤ) :
    (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  LinearMap.mulLeft ℂ (levelAliasFactor L k i p m) ∘ₗ
    aliasMinimiserLinearMap (Blocks.half L k) p m

/-- The amplitude of the alias at `c`: the factor of the alias times the amplitude of the
minimiser. -/
@[simp]
theorem levelAliasAmplitude_apply (L k i : ℕ) (p : Fin 4 → ℝ) (m : Fin 4 → ℤ)
    (c : Fin 4 → ℂ) (μ : Fin 4) :
    levelAliasAmplitude L k i p m c μ =
      levelAliasFactor L k i p m μ * aliasMinimiser (Blocks.half L k) p c m μ :=
  rfl

/-- **The field of a level is the sum of the amplitudes of its aliases**: `V̌_i(θ)` is `|T^{(i)}|`
times the sum of the amplitudes of the aliases `m ∈ box r` of label `θ`. -/
theorem levelField_eq_sum (S : Scales) (k i : ℕ) (q : Site (S.cellNum k)) (c : Fin 4 → ℂ)
    (θ : Site (S.cellNum i)) :
    levelField S k i q c θ = ((S.cellNum i : ℂ) ^ 4) •
      ∑ m ∈ box (Blocks.half S.L k) with aliasLabel (S.cellNum i) q m = θ,
        levelAliasAmplitude S.L k i (momentum q) m c := by
  ext μ
  simp only [levelField, levelAliasAmplitude_apply, levelAliasFactor, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]

/-- **The amplitudes of the aliases are at most a constant times `|c|`** (the field of a level
being linear in the amplitude of the plane wave): `Σ_{m ∈ box r} |w_m| ≤ C |c|`, with a constant
which depends on `L`, `k`, `i`, `p` only: the norms of the linear maps `levelAliasAmplitude` on
`EuclideanSpace ℂ (Fin 4)` (`sqrt_nsq_eq_norm_toLp`). -/
theorem exists_sum_sqrt_nsq_levelAliasAmplitude_le (L k i : ℕ) (p : Fin 4 → ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ c : Fin 4 → ℂ,
      ∑ m ∈ box (Blocks.half L k), √(nsq (levelAliasAmplitude L k i p m c)) ≤ C * √(nsq c) := by
  set e := WithLp.linearEquiv 2 ℂ (Fin 4 → ℂ)
  set f : (Fin 4 → ℤ) → EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) := fun m ↦
    LinearMap.toContinuousLinearMap
      (e.symm.toLinearMap ∘ₗ levelAliasAmplitude L k i p m ∘ₗ e.toLinearMap)
  refine ⟨∑ m ∈ box (Blocks.half L k), ‖f m‖, sum_nonneg fun m _ ↦ norm_nonneg _, fun c ↦ ?_⟩
  rw [sum_mul]
  refine sum_le_sum fun m _ ↦ ?_
  have hfc : WithLp.toLp 2 (levelAliasAmplitude L k i p m c) = f m (WithLp.toLp 2 c) := rfl
  rw [sqrt_nsq_eq_norm_toLp, sqrt_nsq_eq_norm_toLp, hfc]
  exact (f m).le_opNorm _

/-! ### The form of a level on the field of a plane wave -/

/-- **The form of a level on the field of a plane wave, bounded at the aliases** (the proof of
Supplement `S-prop:one-loop-window`, Step 2: the sums of a level are "the sum over `l` of the sums
of the level at the external momentum `p₀ + l`"): if the symbol `r` of the level `i` has norm at
most `δ` at the labels of the aliases `p + 2πm`, `m ∈ box r`, then
`||T^{(k)}|⁻¹ R(V_i)| ≤ L^{4(k-i)} δ (Σ_m |w_m|)²`, with the amplitudes `w_m` of the aliases
(`levelAliasAmplitude`): `V̌_i(θ)` is `|T^{(i)}|` times the sum of the amplitudes of the aliases of
label `θ` (`levelField_eq_sum`), `|T^{(i)}| = L^{k-i} |T^{(k)}|`, and the labels of no alias carry
no field. -/
theorem norm_inv_cellNum_pow_mul_symbolForm_levelField_le (S : Scales) {k i : ℕ} (hi : i ≤ k)
    (hk : k ≤ S.mT + S.k) {r : Site (S.cellNum i) → Matrix (Fin 4) (Fin 4) ℂ}
    {q : Site (S.cellNum k)} {δ : ℝ}
    (hr : ∀ m ∈ box (Blocks.half S.L k), ‖r (aliasLabel (S.cellNum i) q m)‖ ≤ δ)
    (c : Fin 4 → ℂ) :
    ‖((S.cellNum k : ℂ) ^ 4)⁻¹ * symbolForm r (levelField S k i q c)‖ ≤
      ((S.L : ℝ) ^ (k - i)) ^ 4 * δ *
        (∑ m ∈ box (Blocks.half S.L k),
          √(nsq (levelAliasAmplitude S.L k i (momentum q) m c))) ^ 2 := by
  set s := box (Blocks.half S.L k)
  set w := fun m ↦ levelAliasAmplitude S.L k i (momentum q) m c
  set x : Site (S.cellNum i) → Fin 4 → ℂ := fun θ ↦
    ∑ m ∈ s with aliasLabel (S.cellNum i) q m = θ, w m
  set b : Site (S.cellNum i) → ℝ := fun θ ↦
    ∑ m ∈ s with aliasLabel (S.cellNum i) q m = θ, √(nsq (w m))
  set K : ℝ := (S.cellNum k : ℝ)
  set Kᵢ : ℝ := (S.cellNum i : ℝ)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hr 0 (zero_mem_box _))
  have hb (θ : Site (S.cellNum i)) : 0 ≤ b θ := sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  -- the field at a label is at most the sum of the amplitudes of its aliases
  have hx (θ : Site (S.cellNum i)) : nsq (x θ) ≤ b θ ^ 2 := by
    have h := sqrt_sum_norm_sum_sq_le (s.filter fun m ↦ aliasLabel (S.cellNum i) q m = θ) w
    have e : nsq (x θ) =
        ∑ μ, ‖∑ m ∈ s with aliasLabel (S.cellNum i) q m = θ, w m μ‖ ^ 2 := by
      simp only [nsq, x, Finset.sum_apply]
    rw [e, ← Real.sq_sqrt (sum_nonneg fun μ _ ↦ sq_nonneg _)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  -- one label
  have hθ (θ : Site (S.cellNum i)) : ‖r θ‖ * nsq (x θ) ≤ δ * b θ ^ 2 := by
    by_cases h : ∃ m ∈ s, aliasLabel (S.cellNum i) q m = θ
    · obtain ⟨m, hm, rfl⟩ := h
      exact mul_le_mul (hr m hm) (hx _) (nsq_nonneg _) hδ
    · simp only [not_exists, not_and] at h
      have h0 : x θ = 0 :=
        sum_eq_zero fun m hm ↦ absurd (mem_filter.1 hm).2 (h m (mem_filter.1 hm).1)
      rw [h0, show nsq 0 = 0 by simp [nsq], mul_zero]
      positivity
  have hKᵢ : Kᵢ = (S.L : ℝ) ^ (k - i) * K := by
    simp only [Kᵢ, K]
    exact_mod_cast (S.L_pow_sub_mul_cellNum hi hk).symm
  have hK : 0 < K := Nat.cast_pos.2 (NeZero.pos _)
  have hV : levelField S k i q c = fun θ ↦ ((S.cellNum i : ℂ) ^ 4) • x θ :=
    funext (levelField_eq_sum S k i q c)
  have hstar : star ((S.cellNum i : ℂ) ^ 4) * (S.cellNum i : ℂ) ^ 4 = ((Kᵢ ^ 4) ^ 2 : ℝ) := by
    simp only [star_pow, Complex.star_def, Complex.conj_natCast, Kᵢ]
    push_cast
    ring
  rw [hV, symbolForm_smul_field, hstar, symbolForm, ← mul_assoc, ← mul_assoc, norm_mul]
  have hc : ‖((S.cellNum k : ℂ) ^ 4)⁻¹ * ((((Kᵢ ^ 4) ^ 2 : ℝ)) : ℂ) * ((S.cellNum i : ℂ) ^ 4)⁻¹‖ =
      ((S.L : ℝ) ^ (k - i)) ^ 4 := by
    rw [show ((S.cellNum k : ℂ) ^ 4)⁻¹ * ((((Kᵢ ^ 4) ^ 2 : ℝ)) : ℂ) * ((S.cellNum i : ℂ) ^ 4)⁻¹ =
        (((K ^ 4)⁻¹ * (Kᵢ ^ 4) ^ 2 * (Kᵢ ^ 4)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, hKᵢ]
    rw [abs_of_nonneg (by positivity)]
    field_simp
  rw [hc]
  calc ((S.L : ℝ) ^ (k - i)) ^ 4 * ‖∑ θ with θ ≠ 0, star (x θ) ⬝ᵥ (r θ *ᵥ x θ)‖
      ≤ ((S.L : ℝ) ^ (k - i)) ^ 4 * ∑ θ, δ * b θ ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans ?_
        refine (sum_le_sum fun θ _ ↦ (norm_star_dotProduct_mulVec_le (r θ) (x θ)).trans
          (hθ θ)).trans ?_
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun θ _ _ ↦ mul_nonneg hδ (sq_nonneg _)
    _ ≤ ((S.L : ℝ) ^ (k - i)) ^ 4 * (δ * (∑ θ, b θ) ^ 2) := by
        rw [← mul_sum]
        gcongr
        exact sum_sq_le_sq_sum_of_nonneg fun θ _ ↦ hb θ
    _ = _ := by
        rw [sum_fiberwise_of_maps_to fun m _ ↦ mem_univ _]
        ring

/-- **The form of a level on the field of a plane wave, uniformly in the torus**: for every
blocking factor `L`, levels `i ≤ k` and momentum `p` there is a constant `C`, independent of the
torus, such that on every torus of scales `S` with the blocking factor `L`, at the label `q` of
momentum `p` of `T^{(k)}`, `||T^{(k)}|⁻¹ R(V_i)| ≤ C δ |c|²` for every symbol `ρ` of the momenta
of norm at most `δ` at the momenta `reducedAliasMomentum r' p m` (`2r' + 1 = L^{k-i}`) of the
aliases, `m ∈ box r` (`norm_inv_cellNum_pow_mul_symbolForm_levelField_le`,
`Scales.momentum_aliasLabel_eq_reducedAliasMomentum`, `exists_sum_sqrt_nsq_levelAliasAmplitude_le`).
-/
theorem exists_norm_inv_cellNum_pow_mul_symbolForm_levelField_le (L k i : ℕ) (p : Fin 4 → ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ S : Scales, S.L = L → i ≤ k → k ≤ S.mT + S.k →
      ∀ q : Site (S.cellNum k), momentum q = p →
        ∀ (ρ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ) (δ : ℝ),
          (∀ m ∈ box (Blocks.half L k),
            ‖ρ (reducedAliasMomentum (Blocks.half L (k - i)) p m)‖ ≤ δ) →
          ∀ c : Fin 4 → ℂ,
            ‖((S.cellNum k : ℂ) ^ 4)⁻¹ *
                symbolForm (fun θ ↦ ρ (momentum θ)) (levelField S k i q c)‖ ≤
              C * δ * nsq c := by
  obtain ⟨C₀, hC₀, hw⟩ := exists_sum_sqrt_nsq_levelAliasAmplitude_le L k i p
  refine ⟨((L : ℝ) ^ (k - i)) ^ 4 * C₀ ^ 2, by positivity, ?_⟩
  rintro S rfl hi hk q rfl ρ δ hρ c
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hρ 0 (zero_mem_box _))
  refine (norm_inv_cellNum_pow_mul_symbolForm_levelField_le (δ := δ) S hi hk
    (fun m hm ↦ ?_) c).trans ?_
  · rw [S.momentum_aliasLabel_eq_reducedAliasMomentum hi hk]
    exact hρ m hm
  · calc _ ≤ ((S.L : ℝ) ^ (k - i)) ^ 4 * δ * (C₀ * √(nsq c)) ^ 2 := by
          gcongr
          exact hw c
      _ = _ := by
          rw [mul_pow, Real.sq_sqrt (nsq_nonneg c)]
          ring

/-- **Symbols which converge at the aliases give forms which converge** (Supplement
`S-prop:one-loop-window`, Step 2: "as `m → ∞` these sums converge to the alias sums of the
symbols"): if the symbols `ρ_t` of the momenta of the level `i` converge to `ρ` at the momenta
`reducedAliasMomentum r' p m` (`2r' + 1 = L^{k-i}`) of the aliases, `m ∈ box r`, there are numbers
`ε_t → 0` with `||T^{(k)}|⁻¹ (R_{ρ_t}(V_i) - R_ρ(V_i))| ≤ ε_t |c|²` on every torus with the
blocking factor `L`, at the label of momentum `p` of `T^{(k)}`, for every amplitude `c`: the form
is linear in the symbol and bounded at the aliases uniformly in the torus
(`exists_norm_inv_cellNum_pow_mul_symbolForm_levelField_le`). -/
theorem exists_tendsto_inv_cellNum_pow_mul_symbolForm_levelField_sub_le {ι : Type*}
    {l : Filter ι} {L k i : ℕ} {p : Fin 4 → ℝ} {ρ : ι → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ}
    {ρ' : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ}
    (hρ : ∀ m ∈ box (Blocks.half L k),
      Tendsto (fun t ↦ ρ t (reducedAliasMomentum (Blocks.half L (k - i)) p m)) l
        (𝓝 (ρ' (reducedAliasMomentum (Blocks.half L (k - i)) p m)))) :
    ∃ ε : ι → ℝ, Tendsto ε l (𝓝 0) ∧ ∀ t, ∀ S : Scales, S.L = L → i ≤ k → k ≤ S.mT + S.k →
      ∀ q : Site (S.cellNum k), momentum q = p → ∀ c : Fin 4 → ℂ,
        ‖((S.cellNum k : ℂ) ^ 4)⁻¹ *
              symbolForm (fun θ ↦ ρ t (momentum θ)) (levelField S k i q c) -
            ((S.cellNum k : ℂ) ^ 4)⁻¹ *
              symbolForm (fun θ ↦ ρ' (momentum θ)) (levelField S k i q c)‖ ≤
          ε t * nsq c := by
  obtain ⟨C, -, hbound⟩ := exists_norm_inv_cellNum_pow_mul_symbolForm_levelField_le L k i p
  set x := reducedAliasMomentum (Blocks.half L (k - i)) p
  refine ⟨fun t ↦ C * ∑ m ∈ box (Blocks.half L k), ‖ρ t (x m) - ρ' (x m)‖, ?_,
    fun t S hL hi hk q hq c ↦ ?_⟩
  · have h : Tendsto (fun t ↦ ∑ m ∈ box (Blocks.half L k), ‖ρ t (x m) - ρ' (x m)‖) l (𝓝 0) := by
      simpa using tendsto_finsetSum _ fun m hm ↦ tendsto_iff_norm_sub_tendsto_zero.1 (hρ m hm)
    simpa using h.const_mul C
  · have hδ : ∀ m ∈ box (Blocks.half L k), ‖ρ t (x m) - ρ' (x m)‖ ≤
        ∑ m ∈ box (Blocks.half L k), ‖ρ t (x m) - ρ' (x m)‖ := fun m hm ↦
      single_le_sum (f := fun m ↦ ‖ρ t (x m) - ρ' (x m)‖) (fun _ _ ↦ norm_nonneg _) hm
    have h := hbound S hL hi hk q hq (fun y ↦ ρ t y - ρ' y) _ hδ c
    have e : (fun θ ↦ ρ t (momentum θ)) - (fun θ ↦ ρ' (momentum θ)) =
        fun θ : Site (S.cellNum i) ↦ (fun y ↦ ρ t y - ρ' y) (momentum θ) := rfl
    rw [← mul_sub, ← symbolForm_sub, e]
    exact h

end CoreLean.WilsonLoop
