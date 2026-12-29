module

public import CoreLean.WilsonLoop.Core.FibreMinimiser
public import CoreLean.WilsonLoop.Core.LevelSums
public import CoreLean.WilsonLoop.Core.MomentumScales

/-!
# The minimal form read on a level

Supplement `S-lem:level-lift`(v): the minimal form `⟨B^*, Δ_k B⟩` of a plane wave
`B = c e^{ip·y}` of `T^{(k)}` is the minimal form `Π^a_i(V_i^*, V_i)` at the scale `i` of the field
`V_i = a_i Q_i H_k B` of the level `i`.  The Lean field of the level (`levelField`) is
`a_i Q_i A_*`, with the minimiser `A_*` of `S-lem:alias-summability`(ii) in place of `H_k B`, from
which it differs by a gradient, invisible to the forms (see `levelField`).  In momentum space this
is a tower property of the minimisation over the fibres (Core `prop:momentum-space`(iv)): the
fibre of `p` for the ratio `L^k = N n`, `N = L^{k-i}`, `n = L^i`, is the union over the aliases
`m₁ ∈ box s`, `N = 2s + 1`, of `p` for the ratio `N` of the fibres of their momenta
`θ(m₁) = N⁻¹(p + 2πm₁)` for the ratio `n`; the symbols, the averages and the energies factor along
that decomposition, and minimising first on each fine fibre and then over the coarse one is
minimising over the whole fibre.

## Main definitions

* `CoreLean.WilsonLoop.aliasAverage s t p a`: the averages `b(m₁)` of the amplitudes `a` over the
  fibres of the momenta `θ(m₁)` (`MomentumSymbols.aliasMomentum`) of the aliases of `p`.

## Main statements

* `fibreAverage_add_mul`, `fibreEnergy_add_mul`: the average and the energy over the fibre for the
  ratio `N n` are the average over the coarse fibre of the averages over the fine fibres, and `N²`
  times the sum of the energies over the fine fibres.
* `re_minimalSymbol_form_le_sum_of_fibreAverage_eq`, `re_minimalSymbol_form_eq_sum_aliasAverage`:
  **the tower property** (not in the sources), `Δ̂_{Nn}(p)[c] ≤ N² Σ_{m₁} Δ̂_n(θ(m₁))[b(m₁)]` for
  every `b` with the average `c`, with equality at the averages of the minimiser.
* `aliasLabel_add_nsmul`, `momentum_aliasLabel`, `injOn_aliasLabel`: the labels of the aliases on
  the lattice `T^{(i)}` of side `K_i = N K`.
* `levelField_aliasLabel`: the field of the level at the label of the alias `m₁` is
  `|T^{(i)}| a_i b(m₁)`.
* `star_dotProduct_minimalSymbol_mulVec_eq_symbolForm`: **`S-lem:level-lift`(v)** on the symbols.

## Implementation notes

The source proves (v) from the minimality of the minimiser of the averages `Q_i H_k B` in position
space (Core `lem:minimal-sums`, `lem:action-coefficient`(i)).  The proof here is the same
minimality, read in momentum space on the fibres: it needs only the minimisation on one fibre
(upstream's `MomentumSymbols.fibre_minimum`, with the explicit minimiser of
`Core/FibreMinimiser.lean`), and the factorisation of the symbols of two scales
(`Core/MomentumScales.lean`).

## References

* Supplement `S-lem:level-lift`(v), `S-sec:k-step-total`.
* Core `prop:momentum-space`(iv), `eq:minimal-form`.
-/

@[expose] public section

open Finset Matrix CoreLean.MomentumSymbols CoreLean.MomentumMinimal

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The fibres of two scales -/

section TwoScales

variable (s t : ℕ) (p : Fin 4 → ℝ)

/-- **The averages over the fine fibres**: `b(m₁) = Σ_l u_n v^{(n)}_μ(θ(m₁) + l) a_μ(m₁ + N l)`,
the average of the amplitudes `a` at the aliases of `p` for the ratio `N n`, `N = 2s + 1`,
`n = 2t + 1`, over the fibre for the ratio `n` of the momentum `θ(m₁)` of the alias `m₁` of `p` for
the ratio `N`. -/
def aliasAverage (a : (Fin 4 → ℤ) → Fin 4 → ℂ) (m₁ : Fin 4 → ℤ) : Fin 4 → ℂ :=
  fibreAverage t (aliasMomentum s p m₁) fun l ↦ a (m₁ + ((2 * s + 1 : ℕ) : ℤ) • l)

/-- **The average over a fibre of two scales**: for the ratio `N n`, `N = 2s + 1`, `n = 2t + 1`,
the average over the fibre of `p` is the average over the fibre of `p` for the ratio `N` of the
averages over the fibres of the momenta `θ(m₁)` of its aliases for the ratio `n`:
`u_{Nn}(P) v^{(Nn)}_μ(P) = u_N(P) v^{(N)}_μ(P) · u_n(N⁻¹P) v^{(n)}_μ(N⁻¹P)` (`uk_mul`, `vs_mul`),
and the coarse factor is the same on the fine fibre (`uk_shift_nsmul`, `vs_add_two_pi_mul`). -/
theorem fibreAverage_add_mul (a : (Fin 4 → ℤ) → Fin 4 → ℂ) :
    fibreAverage (s + (2 * s + 1) * t) p a = fibreAverage s p (aliasAverage s t p a) := by
  have hn : 2 * t + 1 ≠ 0 := by omega
  ext μ
  rw [fibreAverage, sum_box_add_mul, fibreAverage]
  refine sum_congr rfl fun m₁ _ ↦ ?_
  rw [aliasAverage, fibreAverage, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  have hu : uk (2 * (s + (2 * s + 1) * t) + 1) (shift p (m₁ + ((2 * s + 1 : ℕ) : ℤ) • l)) =
      uk (2 * s + 1) (shift p m₁) * uk (2 * t + 1) (shift (aliasMomentum s p m₁) l) := by
    rw [two_mul_add_mul_add_one, uk_mul hn, ← aliasMomentum, aliasMomentum_add_nsmul, shift_add,
      uk_shift_nsmul (odd_two_mul_add_one s)]
  have hv : vs (2 * (s + (2 * s + 1) * t) + 1) (shift p (m₁ + ((2 * s + 1 : ℕ) : ℤ) • l) μ) =
      vs (2 * s + 1) (shift p m₁ μ) * vs (2 * t + 1) (shift (aliasMomentum s p m₁) l μ) := by
    rw [two_mul_add_mul_add_one, vs_mul hn, ← aliasMomentum_apply, aliasMomentum_add_nsmul]
    congr 1
    have e : shift p (m₁ + ((2 * s + 1 : ℕ) : ℤ) • l) μ =
        shift p m₁ μ + 2 * Real.pi * ((2 * s + 1 : ℕ) * (l μ : ℝ)) := by
      simp only [shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
        Int.cast_natCast]
      ring
    rw [e, vs_add_two_pi_mul]
  rw [hu, hv]
  push_cast
  ring

/-- **The energy over a fibre of two scales**: for the ratio `N n`, `N = 2s + 1`, `n = 2t + 1`,
the energy over the fibre of `p` is `N²` times the sum of the energies over the fibres of the
momenta `θ(m₁)` of its aliases for the ratio `n`: `∂^{(Nn)}(P) = N ∂^{(n)}(N⁻¹ P)`
(`dsym_mul_eq_smul`), and the wedge norm is homogeneous (`wedgeNormSq_smul_left`). -/
theorem fibreEnergy_add_mul (a : (Fin 4 → ℤ) → Fin 4 → ℂ) :
    fibreEnergy (s + (2 * s + 1) * t) p a = ((2 * s + 1 : ℕ) : ℝ) ^ 2 *
      ∑ m₁ ∈ box s, fibreEnergy t (aliasMomentum s p m₁)
        fun l ↦ a (m₁ + ((2 * s + 1 : ℕ) : ℤ) • l) := by
  simp only [fibreEnergy, sum_box_add_mul, two_mul_add_mul_add_one, dsym_mul_eq_smul,
    wedgeNormSq_smul_left, Complex.norm_natCast, ← mul_sum]
  simp only [← aliasMomentum.eq_1, aliasMomentum_add_nsmul]

variable {p}

/-- **The tower property of the minimal forms, the bound** (not in the sources; Core
`prop:momentum-space`(iv) at two scales): for `p ∈ [-π, π]^4 \ {0}`, the ratio `N n`,
`N = 2s + 1`, `n = 2t + 1`, and every family `b` of amplitudes at the aliases `m₁ ∈ box s` of `p`
for the ratio `N` with the average `c`, `Δ̂_{Nn}(p)[c] ≤ N² Σ_{m₁ ∈ box s} Δ̂_n(θ(m₁))[b(m₁)]`:
the minimisers of the fine fibres of the averages `b(m₁)`, glued, have the average `c` and that
energy. -/
theorem re_minimalSymbol_form_le_sum_of_fibreAverage_eq (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0)
    {c : Fin 4 → ℂ} {b : (Fin 4 → ℤ) → Fin 4 → ℂ} (hb : fibreAverage s p b = c) :
    (star c ⬝ᵥ (minimalSymbol (s + (2 * s + 1) * t) p *ᵥ c)).re ≤
      ((2 * s + 1 : ℕ) : ℝ) ^ 2 * ∑ m₁ ∈ box s,
        (star (b m₁) ⬝ᵥ (minimalSymbol t (aliasMomentum s p m₁) *ᵥ b m₁)).re := by
  set r := s + (2 * s + 1) * t
  set a : (Fin 4 → ℤ) → Fin 4 → ℂ := fun m ↦
    aliasMinimiser t (aliasMomentum s p (boxLow s m)) (b (boxLow s m)) (boxHigh s m)
  have ha {m₁ : Fin 4 → ℤ} (hm₁ : m₁ ∈ box s) :
      (fun l ↦ a (m₁ + ((2 * s + 1 : ℕ) : ℤ) • l)) =
        aliasMinimiser t (aliasMomentum s p m₁) (b m₁) := by
    funext l
    simp only [a, boxLow_add_nsmul hm₁, boxHigh_add_nsmul hm₁]
  have hθ {m₁ : Fin 4 → ℤ} (hm₁ : m₁ ∈ box s) := abs_aliasMomentum_le hp hm₁
  have hθ0 (m₁ : Fin 4 → ℤ) := aliasMomentum_ne_zero s hp hp0 m₁
  have hav : fibreAverage r p a = c := by
    rw [fibreAverage_add_mul, ← hb]
    refine fibreAverage_congr fun m₁ hm₁ ↦ ?_
    rw [aliasAverage, ha hm₁, fibreAverage_aliasMinimiser t (hθ hm₁) (hθ0 m₁)]
  calc (star c ⬝ᵥ (minimalSymbol r p *ᵥ c)).re ≤ fibreEnergy r p a := by
        simpa only [hav] using re_minimalSymbol_form_le_fibreEnergy r hp a
    _ = _ := by
        rw [fibreEnergy_add_mul]
        refine congrArg _ (sum_congr rfl fun m₁ hm₁ ↦ ?_)
        rw [ha hm₁, fibreEnergy_aliasMinimiser t (hθ hm₁) (hθ0 m₁)]

/-- **The tower property of the minimal forms** (not in the sources; Core
`prop:momentum-space`(iv) at two scales): for `p ∈ [-π, π]^4 \ {0}` and the ratio `N n`,
`N = 2s + 1`, `n = 2t + 1`, `Δ̂_{Nn}(p)[c] = N² Σ_{m₁ ∈ box s} Δ̂_n(θ(m₁))[b(m₁)]` with the averages
`b = aliasAverage s t p â_*` of the minimiser `â_*` of the fibre of `p` over the fibres of the
momenta `θ(m₁)` of its aliases: the case of equality of
`re_minimalSymbol_form_le_sum_of_fibreAverage_eq`.  Minimising over the fibre of `p` is minimising
first over the fine fibres, at fixed averages, and then over the averages. -/
theorem re_minimalSymbol_form_eq_sum_aliasAverage (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0)
    (c : Fin 4 → ℂ) :
    (star c ⬝ᵥ (minimalSymbol (s + (2 * s + 1) * t) p *ᵥ c)).re =
      ((2 * s + 1 : ℕ) : ℝ) ^ 2 * ∑ m₁ ∈ box s,
        (star (aliasAverage s t p (aliasMinimiser (s + (2 * s + 1) * t) p c) m₁) ⬝ᵥ
          (minimalSymbol t (aliasMomentum s p m₁) *ᵥ
            aliasAverage s t p (aliasMinimiser (s + (2 * s + 1) * t) p c) m₁)).re := by
  refine le_antisymm (re_minimalSymbol_form_le_sum_of_fibreAverage_eq s t hp hp0 ?_) ?_
  · rw [← fibreAverage_add_mul, fibreAverage_aliasMinimiser _ hp hp0]
  · rw [← fibreEnergy_aliasMinimiser _ hp hp0 c, fibreEnergy_add_mul]
    gcongr with m₁ hm₁
    exact re_minimalSymbol_form_le_fibreEnergy t (abs_aliasMomentum_le hp hm₁) _

end TwoScales

/-! ### The labels of the aliases on a finer lattice -/

section Labels

variable {K K' : ℕ} [NeZero K]

omit [NeZero K] in
/-- The label of an alias on the lattice of side `N K` depends on the alias modulo `N`. -/
theorem aliasLabel_add_nsmul {N : ℕ} (hK : N * K = K') (q : Site K) (m l : Fin 4 → ℤ) :
    aliasLabel K' q (m + (N : ℤ) • l) = aliasLabel K' q m := by
  subst hK
  funext μ
  rw [aliasLabel, aliasLabel, ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact ⟨-l μ, by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring⟩

/-- The representative of the label of the alias `m₁ ∈ box s` on the lattice of side
`(2s + 1) K` is `q̃ + K m₁`. -/
theorem valMinAbs_aliasLabel {s : ℕ} (hK : (2 * s + 1) * K = K') (q : Site K) {m₁ : Fin 4 → ℤ}
    (hm₁ : m₁ ∈ box s) (μ : Fin 4) :
    (aliasLabel K' q m₁ μ).valMinAbs = (q μ).valMinAbs + K * m₁ μ := by
  subst hK
  obtain ⟨h1, h2⟩ := (q μ).valMinAbs_mem_Ioc
  have hm := Fintype.mem_piFinset.1 hm₁ μ
  rw [mem_Icc] at hm
  have hK : (0 : ℤ) ≤ K := Int.natCast_nonneg K
  have e1 := mul_nonneg hK (by linarith : (0 : ℤ) ≤ m₁ μ + s)
  have e2 := mul_nonneg hK (by linarith : (0 : ℤ) ≤ s - m₁ μ)
  rw [aliasLabel, ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_, ?_⟩ <;> push_cast <;> nlinarith

/-- **The momentum of the label of an alias** `m₁ ∈ box s` on the lattice of side `(2s + 1) K` is
`θ(m₁) = (2s + 1)⁻¹ (p + 2πm₁)`, with no reduction modulo `2π`. -/
theorem momentum_aliasLabel {s : ℕ} (hK : (2 * s + 1) * K = K') (q : Site K) {m₁ : Fin 4 → ℤ}
    (hm₁ : m₁ ∈ box s) : momentum (aliasLabel K' q m₁) = aliasMomentum s (momentum q) m₁ := by
  have hK₀ : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  funext μ
  simp only [momentum, valMinAbs_aliasLabel hK q hm₁, aliasMomentum, shift, Pi.smul_apply,
    smul_eq_mul, ← hK]
  push_cast
  field_simp

/-- The aliases `m₁ ∈ box s` have distinct labels on the lattice of side `(2s + 1) K` (upstream's
`MomentumTorus.Phi_injective`, `aliasLabel_eq_Phi`). -/
theorem injOn_aliasLabel {s : ℕ} (hK : (2 * s + 1) * K = K') (q : Site K) :
    Set.InjOn (aliasLabel K' q) (box s) := by
  subst hK
  intro m hm m' hm' h
  simpa using MomentumTorus.Phi_injective s K (a₁ := (q, ⟨m, hm⟩)) (a₂ := (q, ⟨m', hm'⟩)) h

omit [NeZero K] in
/-- The label of the alias `m ∈ box (s + (2s + 1) t)` is the label of its low digits
`boxLow s m ∈ box s`. -/
theorem aliasLabel_boxLow {s : ℕ} (hK : (2 * s + 1) * K = K') (q : Site K) (m : Fin 4 → ℤ) :
    aliasLabel K' q (boxLow s m) = aliasLabel K' q m := by
  conv_rhs => rw [← boxLow_add_nsmul_boxHigh s m]
  exact (aliasLabel_add_nsmul hK q _ _).symm

end Labels

/-! ### The minimal form read on a level -/

section Level

variable (S : Scales) {k i : ℕ}

/-- **The field of a level at the label of an alias**: for `m₁ ∈ box s`, `L^{k-i} = 2s + 1`,
`V̌_i(θ(m₁)) = |T^{(i)}| a_i b(m₁)` with the average `b(m₁)` of the minimiser `â_*` over the fibre
of the momentum `θ(m₁)` of the alias for the ratio `L^i` (`aliasAverage`), `a_i = L^{-(k-i)}`. -/
theorem levelField_aliasLabel (hi : i ≤ k) (hk : k ≤ S.mT + S.k) (q : Site (S.cellNum k))
    (c : Fin 4 → ℂ) {m₁ : Fin 4 → ℤ} (hm₁ : m₁ ∈ box (Blocks.half S.L (k - i))) :
    levelField S k i q c (aliasLabel (S.cellNum i) q m₁) =
      ((S.cellNum i : ℂ) ^ 4 * (((S.L : ℝ) ^ (k - i))⁻¹ : ℝ)) •
        aliasAverage (Blocks.half S.L (k - i)) (Blocks.half S.L i) (momentum q)
          (aliasMinimiser (Blocks.half S.L k) (momentum q) c) m₁ := by
  set s := Blocks.half S.L (k - i)
  set t := Blocks.half S.L i
  have hN : 2 * s + 1 = S.L ^ (k - i) := Blocks.two_half_add_one S.odd_L _
  have hn : S.L ^ i = 2 * t + 1 := (Blocks.two_half_add_one S.odd_L _).symm
  have hK : (2 * s + 1) * S.cellNum k = S.cellNum i := by
    rw [hN]; exact S.L_pow_sub_mul_cellNum hi hk
  have e (m : Fin 4 → ℤ) : ((S.L : ℝ) ^ (k - i))⁻¹ • shift (momentum q) m =
      aliasMomentum s (momentum q) m :=
    (aliasMomentum_half S.odd_L _ _ _).symm
  ext μ
  rw [levelField, sum_filter, Blocks.half_eq_add_mul S.odd_L hi, sum_box_add_mul,
    sum_eq_single_of_mem m₁ hm₁]
  · simp only [aliasAverage, fibreAverage, Pi.smul_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    have eμ := congrFun (e (m₁ + ((2 * s + 1 : ℕ) : ℤ) • l)) μ
    simp only [Pi.smul_apply, smul_eq_mul] at eμ
    rw [aliasLabel_add_nsmul hK]
    simp only [↓reduceIte]
    rw [e, eμ, aliasMomentum_add_nsmul, hn]
    push_cast
    ring
  · intro m₁' hm₁' hne
    refine sum_eq_zero fun l _ ↦ ?_
    rw [aliasLabel_add_nsmul hK, ite_eq_right_iff]
    exact fun h ↦ absurd (injOn_aliasLabel hK q hm₁' hm₁ h) hne

/-- **The field of a level vanishes off the labels of the aliases**: `V̌_i(θ) = 0` unless `θ` is
the label of an alias `m₁ ∈ box s`, `L^{k-i} = 2s + 1`. -/
theorem levelField_eq_zero (hi : i ≤ k) (hk : k ≤ S.mT + S.k) (q : Site (S.cellNum k))
    (c : Fin 4 → ℂ) {θ : Site (S.cellNum i)}
    (hθ : θ ∉ (box (Blocks.half S.L (k - i))).image (aliasLabel (S.cellNum i) q)) :
    levelField S k i q c θ = 0 := by
  have hK : (2 * Blocks.half S.L (k - i) + 1) * S.cellNum k = S.cellNum i := by
    rw [Blocks.two_half_add_one S.odd_L]; exact S.L_pow_sub_mul_cellNum hi hk
  ext μ
  rw [levelField, filter_eq_empty_iff.2 fun m _ hm ↦ hθ (mem_image.2 ⟨_, boxLow_mem _ m, ?_⟩),
    sum_empty, mul_zero, Pi.zero_apply]
  rw [aliasLabel_boxLow hK, hm]

/-- **The action, read on the levels** (Supplement `S-lem:level-lift`(v) on the symbols): for a
level `i ≤ k`, the minimal form of the plane wave `B = c e^{ip·y}`, `p ≠ 0`, of `T^{(k)}` is
the minimal form at the scale `i` of the field `V_i` of the level:
`star c ⬝ᵥ Δ̂_k(p) c = |T^{(k)}|⁻¹ R^a_i(V_i)` with the form `R^a_i` of the symbol `Δ̂_i` on
`T^{(i)}` (`symbolForm`), that is `⟨B^*, Δ_k B⟩ = Π^a_i(V_i^*, V_i)` with
`⟨B^*, Δ_k B⟩ = |T^{(k)}| star c ⬝ᵥ Δ̂_k(p) c`.  The source states (v) for the levels
`1 ≤ j ≤ k`, on which `U_j` and `Π^a_j` are defined; the statement here holds for `0 ≤ i ≤ k`, and
its case `i = 0` (`Δ̂_0` the bare curvature form, `σ = 1`) is `S-lem:alias-summability`(i) on the
symbols, `⟨B, Δ_k B⟩ = ⟨∂(a_0 A_*), ∂(a_0 A_*)⟩`.  The source proves (v) from the minimality of
the minimiser of the averages `Q_i H_k B` (Core `lem:minimal-sums`, `lem:action-coefficient`(i));
here it is the same minimality read on the fibres of the aliases in momentum space
(`re_minimalSymbol_form_eq_sum_aliasAverage`): on the label of the alias `m₁` of `p` the field of
the level is `|T^{(i)}| a_i b(m₁)` (`levelField_aliasLabel`), and it vanishes off these labels
(`levelField_eq_zero`). -/
theorem star_dotProduct_minimalSymbol_mulVec_eq_symbolForm (hi : i ≤ k) (hk : k ≤ S.mT + S.k)
    {q : Site (S.cellNum k)} (hq : q ≠ 0) (c : Fin 4 → ℂ) :
    star c ⬝ᵥ (minimalSymbol (Blocks.half S.L k) (momentum q) *ᵥ c) =
      ((S.cellNum k : ℂ) ^ 4)⁻¹ *
        symbolForm (fun θ ↦ minimalSymbol (Blocks.half S.L i) (momentum θ))
          (levelField S k i q c) := by
  set s := Blocks.half S.L (k - i)
  set t := Blocks.half S.L i
  set p := momentum q
  have hN : 2 * s + 1 = S.L ^ (k - i) := Blocks.two_half_add_one S.odd_L _
  have hK : (2 * s + 1) * S.cellNum k = S.cellNum i := by
    rw [hN]; exact S.L_pow_sub_mul_cellNum hi hk
  have hp : ∀ μ, |p μ| ≤ Real.pi := abs_momentum_le q
  have hp0 : p ≠ 0 := fun h ↦ hq (momentum_eq_zero_iff.1 h)
  have h := re_minimalSymbol_form_eq_sum_aliasAverage s t hp hp0 c
  rw [← Blocks.half_eq_add_mul S.odd_L hi] at h
  set b := aliasAverage s t p (aliasMinimiser (Blocks.half S.L k) p c)
  set z : ℝ := (S.cellNum i : ℝ) ^ 4 * ((S.L : ℝ) ^ (k - i))⁻¹
  have hF {m₁ : Fin 4 → ℤ} (hm₁ : m₁ ∈ box s) :
      star (levelField S k i q c (aliasLabel (S.cellNum i) q m₁)) ⬝ᵥ
          (minimalSymbol t (momentum (aliasLabel (S.cellNum i) q m₁)) *ᵥ
            levelField S k i q c (aliasLabel (S.cellNum i) q m₁)) =
        ((z ^ 2 * (star (b m₁) ⬝ᵥ (minimalSymbol t (aliasMomentum s p m₁) *ᵥ b m₁)).re : ℝ) :
          ℂ) := by
    rw [levelField_aliasLabel S hi hk q c hm₁, momentum_aliasLabel hK q hm₁, star_smul,
      mulVec_smul, dotProduct_smul, smul_dotProduct, Complex.ofReal_mul (z ^ 2),
      ofReal_re_minimalSymbol_form]
    simp only [z, smul_eq_mul, Complex.star_def, map_mul, map_pow, Complex.conj_ofReal,
      Complex.conj_natCast]
    push_cast
    ring
  have h0 : ∑ θ with θ ≠ 0, star (levelField S k i q c θ) ⬝ᵥ
        (minimalSymbol t (momentum θ) *ᵥ levelField S k i q c θ) =
      ∑ θ, star (levelField S k i q c θ) ⬝ᵥ
        (minimalSymbol t (momentum θ) *ᵥ levelField S k i q c θ) := by
    refine sum_filter_of_ne fun θ _ h hθ ↦ h ?_
    rw [hθ, levelField_zero S hi hk hq c, star_zero, zero_dotProduct]
  unfold symbolForm
  rw [h0, ← sum_subset (subset_univ _) fun θ _ hθ ↦ by
      rw [levelField_eq_zero S hi hk q c hθ, star_zero, zero_dotProduct],
    sum_image (injOn_aliasLabel hK q), sum_congr rfl fun m₁ hm₁ ↦ hF hm₁,
    ← ofReal_re_minimalSymbol_form]
  rw [h, ← Complex.ofReal_sum, ← mul_sum]
  generalize ∑ m₁ ∈ box s, (star (b m₁) ⬝ᵥ (minimalSymbol t (aliasMomentum s p m₁) *ᵥ b m₁)).re = X
  have hL : (S.L : ℝ) ^ (k - i) = ((2 * s + 1 : ℕ) : ℝ) := by rw [hN]; push_cast; rfl
  have hKi : (S.cellNum i : ℝ) = ((2 * s + 1 : ℕ) : ℝ) * S.cellNum k := by rw [← hK]; push_cast; rfl
  have hK₀ : (S.cellNum k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  have hN₀ : ((2 * s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have key : ((2 * s + 1 : ℕ) : ℝ) ^ 2 * X =
      ((S.cellNum k : ℝ) ^ 4)⁻¹ * (((S.cellNum i : ℝ) ^ 4)⁻¹ * (z ^ 2 * X)) := by
    simp only [z, hL, hKi]
    field_simp
  rw [key]
  push_cast
  ring

end Level

end CoreLean.WilsonLoop
