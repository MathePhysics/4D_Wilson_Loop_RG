module

public import CoreLean.WilsonLoop.Core.LevelAverage
public import CoreLean.WilsonLoop.Core.LevelLift
public import CoreLean.WilsonLoop.Lattice.ConfigCastGroup

/-!
# The minimiser at the trivial background in position space, and the fields of the levels

The fine field which carries a plane wave `B = c e^{ip·y}` of `T^{(k)}` is a sum over the aliases
`p + l`, `l = 2πm`, of its momentum (the proof of Supplement `S-lem:alias-summability`(ii)):
`A(x) = Σ_l â(l) e^{i(p+l)·x}` on `T^{(0)}`.  This file puts these fields on the lattice, computes
the averages `Q_i = Q_i(id)` of the plane waves (Core `eq:average-symbols` in position space), and
shows that the transform of the field `a_i Q_i A_*` of the level `i`, for the minimiser `A_*` of
`S-lem:alias-summability`(ii), is `levelField` (Supplement `S-lem:level-sums`, `V_i = a_i Q_i H_k B`
up to a gradient).

## Main definitions

* `CoreLean.WilsonLoop.aliasField r K' q a`: the field `Σ_{m ∈ box r} a(m) e^{i(p+2πm)·x}` on the
  lattice `(ℤ/K')^4` of the family `a` of amplitudes at the aliases of the momentum `p` of `q`.
* `CoreLean.WilsonLoop.Scales.aliasMinimiserField S k q c`: the minimiser `A_*` on the fine lattice
  of the scales `S`, the field of the amplitudes `aliasMinimiser`, for the plane wave `c e^{ip·y}`
  of the label `q` of `T^{(k)}`.

## Main statements

* `MomentumTorus.Us_intCast`, `MomentumTorus.Vs_intCast`: upstream's symbols of the block and the
  path means at an integer label `z` are `u_k(2πz/K)` and `v_μ(2πz/K)`.
* `MomentumTorus.Qop_ch_intCast`, `Scales.levelAverage_planeWaveField_intCast`: **`Q_i` on a plane
  wave** (Core `eq:average-symbols`, `prop:momentum-space`(i)): the average of `c e^{iP·x}` is
  `(u_i(P) v_{i,μ}(P) c_μ)_μ e^{iP·y}`.
* `planeWave_aliasLabel`: the plane wave of the label of an alias is `x ↦ e^{i(p+2πm)·x}`.
* `bondTransform_sum_planeWaveField`, `bondTransform_aliasField`,
  `bondTransform_aliasField_aliasLabel`: the transforms of the sums of plane waves.
* `Scales.levelAverage_aliasField`: the average of the level `i` of the field of the aliases.
* `Scales.levelAverage_aliasField_self`: at the level `k` it is the plane wave of the average
  `fibreAverage` over the fibre; `Scales.levelAverage_aliasMinimiserField_self`: **`Q_k A_* = B`**.
* `Scales.levelField_eq_bondTransform`, `Scales.bondField_levelField`: **the field of a level is
  `a_i Q_i A_*`**, `V̌_i = (a_i Q_i A_*)ˇ`.

## Implementation notes

* **Units.**  As in `Core/LevelSums.lean`: the momenta are in the units of `T^{(k)}`; the alias
  `p + 2πm` has on `T^{(0)}` the label `aliasLabel |T^{(0)}|^{1/4} q m`, the plane wave
  `x ↦ e^{i(p+2πm)·x}` at the points `x = a_0 z` (`planeWave_apply_eq_exp`,
  `exp_momentum_aliasLabel`).  The plane waves of the integer labels `z` are those of the momenta
  `P = 2πz/K`, not reduced modulo `2π`, at which the symbols of the averages are evaluated.
* **The averages of the plane waves.**  They are read off upstream's spectral form of `Q_i`
  (`MomentumTorus.Qop_spec`); the symbols of upstream's `MomentumTorus.average_symbols` are at the
  labels `Φ(q, m) = q̃ + Km`, of which every integer label is one (`exists_Phi_eq_intCast`).  This
  replaces the matching of the aliases `Φ(θ, m')` of the momenta `θ` of `T^{(i)}` with the aliases
  of `p` in `Scales.bondTransform_levelAverage`.

## References

* Supplement `S-lem:alias-summability`(ii), `S-lem:level-sums`, `S-lem:level-lift`(iii).
* Core `def:symbols`, `prop:momentum-space`(i), `eq:average-symbols`.
-/

@[expose] public section

open Finset CoreLean.MomentumSymbols CoreLean.MomentumMinimal

noncomputable section

namespace CoreLean

/-! ### The symbols of the averages at the integer labels -/

namespace MomentumTorus

open TorusFourier

variable (r K : ℕ) [NeZero K]

/-- **Every integer label is a label `Φ(q, m)` of an alias**: the label of `z ∈ ℤ^4` in
`(ℤ/nK)^4` is `Φ(q, m) = q̃ + Km` for `q = z mod K` and `m = (z - q̃)/K`, and the momentum of the
alias is `p + 2πm = 2πz/K`, `p = 2πq̃/K`. -/
theorem exists_Phi_eq_intCast (z : Fin 4 → ℤ) :
    ∃ (q : TorusFourier.Tor K) (m : Fin 4 → ℤ), Phi r K q m = (fun σ ↦ (z σ : ZMod (NN r K))) ∧
      shift (pk K q) m = fun σ ↦ 2 * Real.pi * z σ / K := by
  set q : TorusFourier.Tor K := fun σ ↦ (z σ : ZMod K)
  have hd (σ : Fin 4) : (K : ℤ) ∣ z σ - rep K q σ :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (by rw [rep, ZMod.coe_valMinAbs])
  choose m hm using hd
  have hz (σ : Fin 4) : rep K q σ + K * m σ = z σ := by rw [← hm σ]; ring
  refine ⟨q, m, funext fun σ ↦ by rw [Phi, hz], funext fun σ ↦ ?_⟩
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  rw [shift, pk, ← hz σ]
  push_cast
  field_simp

/-- **The block mean of the characters at an integer label** `z`: `U(z) = u_k(2πz/K)`,
`n = 2r + 1` (upstream's `Us_Phi`, at every integer label). -/
theorem Us_intCast (z : Fin 4 → ℤ) :
    Us r K (fun σ ↦ (z σ : ZMod (NN r K))) =
      (uk (2 * r + 1) (fun σ ↦ 2 * Real.pi * z σ / K) : ℂ) := by
  obtain ⟨q, m, h, h'⟩ := exists_Phi_eq_intCast r K z
  rw [← h, Us_Phi, h']

/-- **The path mean of the characters at an integer label** `z`: `V_μ(z) = v_μ(2πz/K)`,
`n = 2r + 1` (upstream's `Vs_Phi`, at every integer label). -/
theorem Vs_intCast (z : Fin 4 → ℤ) (μ : Fin 4) :
    Vs r K (fun σ ↦ (z σ : ZMod (NN r K))) μ = vs (2 * r + 1) (2 * Real.pi * z μ / K) := by
  obtain ⟨q, m, h, h'⟩ := exists_Phi_eq_intCast r K z
  rw [← h, Vs_Phi, h']

/-- The reduction of the integer label `z` of `(ℤ/nK)^4` is the integer label `z` of `(ℤ/K)^4`. -/
theorem red_intCast (z : Fin 4 → ℤ) :
    red r K (fun σ ↦ (z σ : ZMod (NN r K))) = fun σ ↦ (z σ : ZMod K) := by
  funext σ
  rw [red, ← ZMod.cast_eq_val, ZMod.cast_intCast (Dvd.intro_left _ rfl)]

/-- **`Q_k` on a plane wave** (Core `eq:average-symbols`, `prop:momentum-space`(i), in position
space): the average `Q_k = Q_k(id)` of the plane wave `x ↦ c_ν χ_z(x)` of the integer label `z` of
`T^{(0)} = (ℤ/nK)^4` is the plane wave `y ↦ u_k(P) v_μ(P) c_μ χ_z(y)` of `T^{(k)} = (ℤ/K)^4`, with
the momentum `P = 2πz/K` of `z` in the units of `T^{(k)}`. -/
theorem Qop_ch_intCast (z : Fin 4 → ℤ) (c : Fin 4 → ℂ) (μ : Fin 4) (y : TorusFourier.Tor K) :
    Qop r K (fun ν x ↦ c ν * ch (fun σ ↦ (z σ : ZMod (NN r K))) x) μ y =
      (uk (2 * r + 1) (fun σ ↦ 2 * Real.pi * z σ / K) : ℂ) *
        vs (2 * r + 1) (2 * Real.pi * z μ / K) * c μ * ch (fun σ ↦ (z σ : ZMod K)) y := by
  set s₀ : TorusFourier.Tor (NN r K) := fun σ ↦ (z σ : ZMod (NN r K))
  have hhat (s : TorusFourier.Tor (NN r K)) :
      hat (fun x ↦ c μ * ch s₀ x) s = if s = s₀ then ((NN r K : ℕ) : ℂ) ^ 4 * c μ else 0 := by
    have h := congrFun (WilsonLoop.bondTransform_planeWaveField s₀ c s) μ
    simp only [WilsonLoop.bondTransform, WilsonLoop.planeWaveField,
      WilsonLoop.planeWave_apply_eq_ch] at h
    rw [h]
    split_ifs <;> simp
  rw [Qop_spec]
  simp only [hhat, mul_ite, mul_zero]
  rw [sum_ite_eq' univ s₀]
  simp only [mem_univ, ↓reduceIte]
  rw [red_intCast, Us_intCast, Vs_intCast]
  have hN : ((NN r K : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  field_simp

end MomentumTorus

namespace WilsonLoop

/-! ### Plane waves on lattices of the same size -/

/-- The plane waves are transported with the sites. -/
theorem planeWave_cast {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n') (q x : Site n) :
    planeWave (q.cast h) (x.cast h) = planeWave q x := by
  subst h
  rfl

/-- **The plane wave of a transported label** is the plane wave read along the transport back
(`planeWave_cast`). -/
theorem planeWave_cast_eq_compAddMonoidHom {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n')
    (s : Site n) :
    planeWave (s.cast h) =
      (planeWave s).compAddMonoidHom (Site.castAddEquiv h.symm).toAddMonoidHom := by
  ext x
  obtain ⟨y, rfl⟩ := Site.cast_surjective h x
  rw [AddChar.compAddMonoidHom_apply, AddEquiv.coe_toAddMonoidHom, Site.castAddEquiv_apply,
    Site.cast_cast, Site.cast_rfl, planeWave_cast]

section PlaneWave

variable {K : ℕ} [NeZero K]

/-- A complex multiple of a plane wave is the plane wave of the multiple amplitude. -/
theorem smul_planeWaveField (a : ℂ) (q : Site K) (c : Fin 4 → ℂ) :
    a • planeWaveField q c = planeWaveField q (a • c) := by
  funext b
  simp only [planeWaveField, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- A sum of plane waves of the same label is the plane wave of the sum of the amplitudes. -/
theorem sum_planeWaveField {ι : Type*} (s : Finset ι) (q : Site K) (c : ι → Fin 4 → ℂ) :
    ∑ m ∈ s, planeWaveField q (c m) = planeWaveField q (∑ m ∈ s, c m) := by
  funext b
  simp only [planeWaveField, Finset.sum_apply, sum_mul]

/-- **The transform of a sum of plane waves**:
`(Σ_m c(m) e^{ip(m)·y})ˇ(θ) = K⁴ Σ_{m : q(m) = θ} c(m)`, the sum over the members whose label
`q(m)` is `θ` (`bondTransform_planeWaveField`). -/
theorem bondTransform_sum_planeWaveField {ι : Type*} (s : Finset ι) (q : ι → Site K)
    (c : ι → Fin 4 → ℂ) (θ : Site K) :
    bondTransform (∑ m ∈ s, planeWaveField (q m) (c m)) θ =
      ((K : ℂ) ^ 4) • ∑ m ∈ s with q m = θ, c m := by
  rw [← coe_bondTransformEquiv, map_sum, Finset.sum_apply, sum_filter, smul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [coe_bondTransformEquiv, bondTransform_planeWaveField, smul_ite, smul_zero]
  simp only [eq_comm]

end PlaneWave

/-! ### The fields of the aliases -/

section Alias

variable {K K' : ℕ}

/-- **The field of a family of amplitudes at the aliases** (the proof of Supplement
`S-lem:alias-summability`(ii)): `A(μ, x) = Σ_{m ∈ box r} a_μ(m) e^{i(p+2πm)·x}` on the lattice
`(ℤ/K')^4`, for the momentum `p` of the label `q` of `(ℤ/K)^4`, the sum of the plane waves of the
labels `aliasLabel K' q m` of the aliases.  For `K' = (2r + 1)K` these are the distinct momenta
of `(ℤ/K')^4` which reduce to `p` (upstream's `MomentumTorus.Phi_bij`). -/
def aliasField (r K' : ℕ) [NeZero K'] (q : Site K) (a : (Fin 4 → ℤ) → Fin 4 → ℂ) :
    Fin 4 × Site K' → ℂ :=
  ∑ m ∈ box r, planeWaveField (aliasLabel K' q m) (a m)

/-- **The plane wave of the label of an alias** is `x ↦ e^{i(p+2πm)·x}` at the points
`x = (K/K') x̃` of the lattice `(ℤ/K')^4`, `x̃ ∈ ℤ^4` the representatives of the coordinates: on
`T^{(0)}`, `K' = L^k K`, these are the points of the spacing `a_0 = L^{-k}` in the units of
`T^{(k)}` (`exists_momentum_aliasLabel_eq`). -/
theorem planeWave_aliasLabel [NeZero K] [NeZero K'] (q : Site K) (m : Fin 4 → ℤ) (x : Site K') :
    planeWave (aliasLabel K' q m) x = Complex.exp (Complex.I *
      ∑ σ, (shift (momentum q) m σ * ((K : ℝ) / K' * (x σ).valMinAbs) : ℝ)) := by
  choose t ht using exists_momentum_aliasLabel_eq (K' := K') q m
  have h : ∑ σ, momentum (aliasLabel K' q m) σ * (x σ).valMinAbs =
      ∑ σ, shift (momentum q) m σ * ((K : ℝ) / K' * (x σ).valMinAbs) +
        ((∑ σ, t σ * (x σ).valMinAbs : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [ht, Int.cast_sum, Int.cast_mul, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun σ _ ↦ by ring
  rw [planeWave_apply_eq_exp, h, Complex.ofReal_add, mul_add, Complex.exp_add]
  push_cast
  rw [show Complex.I * ((∑ σ, (t σ : ℂ) * ((x σ).valMinAbs : ℂ)) * (2 * Real.pi)) =
      ((∑ σ, t σ * (x σ).valMinAbs : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The field of the aliases at a bond. -/
theorem aliasField_apply [NeZero K'] (r : ℕ) (q : Site K) (a : (Fin 4 → ℤ) → Fin 4 → ℂ)
    (b : Fin 4 × Site K') :
    aliasField r K' q a b = ∑ m ∈ box r, a m b.1 * planeWave (aliasLabel K' q m) b.2 := by
  simp only [aliasField, Finset.sum_apply]
  rfl

/-- The field of the aliases depends only on the amplitudes at the aliases `m ∈ box r`. -/
theorem aliasField_congr [NeZero K'] {r : ℕ} (q : Site K) {a a' : (Fin 4 → ℤ) → Fin 4 → ℂ}
    (h : ∀ m ∈ box r, a m = a' m) : aliasField r K' q a = aliasField r K' q a' :=
  sum_congr rfl fun m hm ↦ by rw [h m hm]

/-- **The transform of the field of the aliases**: `Ǎ(ξ) = K'⁴ Σ_{m : label(m) = ξ} a(m)`. -/
theorem bondTransform_aliasField [NeZero K'] (r : ℕ) (q : Site K) (a : (Fin 4 → ℤ) → Fin 4 → ℂ)
    (ξ : Site K') :
    bondTransform (aliasField r K' q a) ξ =
      ((K' : ℂ) ^ 4) • ∑ m ∈ box r with aliasLabel K' q m = ξ, a m :=
  bondTransform_sum_planeWaveField _ _ _ ξ

/-- **The transform of the field of the aliases at the label of an alias**: on the lattice of side
`K' = (2r + 1)K`, `Ǎ(q̃ + Km) = K'⁴ a(m)` for `m ∈ box r`, the labels of the aliases being
distinct (`injOn_aliasLabel`). -/
theorem bondTransform_aliasField_aliasLabel [NeZero K] [NeZero K'] {r : ℕ}
    (hK : (2 * r + 1) * K = K') (q : Site K) (a : (Fin 4 → ℤ) → Fin 4 → ℂ) {m : Fin 4 → ℤ}
    (hm : m ∈ box r) :
    bondTransform (aliasField r K' q a) (aliasLabel K' q m) = ((K' : ℂ) ^ 4) • a m := by
  rw [bondTransform_aliasField, sum_filter, sum_eq_single_of_mem m hm fun m' hm' hne ↦ ?_]
  · simp
  · exact ite_eq_right_iff.2 fun h ↦ absurd (injOn_aliasLabel hK q hm' hm h) hne

end Alias

/-- **The label of an alias on the coarse lattice is the label itself**: `q̃ + Km = q` in
`(ℤ/K)^4`. -/
@[simp]
theorem aliasLabel_self {K : ℕ} (q : Site K) (m : Fin 4 → ℤ) : aliasLabel K q m = q := by
  funext μ
  simp [aliasLabel]

/-! ### The averages of the fields of the aliases -/

namespace Scales

variable (S : Scales) {i k : ℕ}

/-- **`Q_i` on a plane wave** (Core `eq:average-symbols`, `prop:momentum-space`(i), in position
space): the average `Q_i = Q_i(id)` of the plane wave `c e^{iP·x}` of the integer label `z` of the
fine lattice is the plane wave `(u_i(P) v_{i,μ}(P) c_μ)_μ e^{iP·y}` of the label `z` of `T^{(i)}`,
with the momentum `P = 2πz/|T^{(i)}|^{1/4}` in the units of `T^{(i)}` and the symbols `u_i`,
`v_{i,μ}` of the ratio `L^i` (upstream's `uk`, `vs`). -/
theorem levelAverage_planeWaveField_intCast (hi : i ≤ S.mT + S.k) (z : Fin 4 → ℤ)
    (c : Fin 4 → ℂ) :
    S.levelAverage ℂ i hi (planeWaveField (fun σ ↦ (z σ : ZMod S.size)) c) =
      planeWaveField (fun σ ↦ (z σ : ZMod (S.cellNum i))) fun μ ↦
        (uk (S.L ^ i) (fun σ ↦ 2 * Real.pi * z σ / S.cellNum i) : ℂ) *
          vs (S.L ^ i) (2 * Real.pi * z μ / S.cellNum i) * c μ := by
  funext b
  have hA : (fun ν x ↦ planeWaveField (fun σ ↦ (z σ : ZMod S.size)) c
      (ν, Site.cast (S.nn_half_cellNum hi) x)) = fun ν x ↦ c ν *
        TorusFourier.ch
          (fun σ ↦ (z σ : ZMod (MomentumTorus.NN (Blocks.half S.L i) (S.cellNum i)))) x := by
    funext ν x
    rw [planeWaveField, ← Site.cast_intCast (S.nn_half_cellNum hi), planeWave_cast,
      planeWave_apply_eq_ch]
  rw [levelAverage_complex_apply, hA, MomentumTorus.Qop_ch_intCast, Blocks.two_half_add_one S.odd_L,
    planeWaveField, planeWave_apply_eq_ch]

/-- **The average of the level `i` of the field of the aliases** (the proof of Supplement
`S-lem:level-sums`, "The level `j`", and `eq:average-symbols`): for `i ≤ k`, the field of the
amplitudes `a` at the aliases `p + 2πm`, `m ∈ box r`, `2r + 1 = L^k`, of the momentum `p` of a
label `q` of `T^{(k)}`, on the fine lattice, has the average
`Q_i A = Σ_m (u_i v_{i,μ}(a_i(p + 2πm)) a_μ(m))_μ e^{iθ(m)·y}`, `a_i = L^{-(k-i)}`, with the label
`θ(m)` of the alias on `T^{(i)}` (`aliasLabel`). -/
theorem levelAverage_aliasField (hi : i ≤ k) (hk : k ≤ S.mT + S.k) (q : Site (S.cellNum k))
    (a : (Fin 4 → ℤ) → Fin 4 → ℂ) :
    S.levelAverage ℂ i (hi.trans hk) (aliasField (Blocks.half S.L k) S.size q a) =
      ∑ m ∈ box (Blocks.half S.L k), planeWaveField (aliasLabel (S.cellNum i) q m) fun μ ↦
        (uk (S.L ^ i) (((S.L : ℝ) ^ (k - i))⁻¹ • shift (momentum q) m) : ℂ) *
          vs (S.L ^ i) (((S.L : ℝ) ^ (k - i))⁻¹ * shift (momentum q) m μ) * a m μ := by
  rw [aliasField, map_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  have e (σ : Fin 4) : 2 * Real.pi * (((q σ).valMinAbs + S.cellNum k * m σ : ℤ) : ℝ) /
      S.cellNum i = ((S.L : ℝ) ^ (k - i))⁻¹ * shift (momentum q) m σ := by
    have hK : (S.cellNum k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
    rw [← S.cellNum_div_cellNum hi hk, shift, momentum]
    push_cast
    field_simp
  exact (S.levelAverage_planeWaveField_intCast (hi.trans hk) _ (a m)).trans (by simp only [e]; rfl)

/-- **The average of the level `k` of the field of the aliases is the plane wave of its average
over the fibre** (Core `prop:momentum-space`(iv), the constraint `Q_k A = c e^{ip·y}` on one
fibre): `Q_k A = b e^{ip·y}` with `b_μ = Σ_m u_k(p + 2πm) v_μ(p + 2πm) a_μ(m)`
(`fibreAverage`). -/
theorem levelAverage_aliasField_self (hk : k ≤ S.mT + S.k) (q : Site (S.cellNum k))
    (a : (Fin 4 → ℤ) → Fin 4 → ℂ) :
    S.levelAverage ℂ k hk (aliasField (Blocks.half S.L k) S.size q a) =
      planeWaveField q (fibreAverage (Blocks.half S.L k) (momentum q) a) := by
  rw [S.levelAverage_aliasField le_rfl hk]
  simp only [aliasLabel_self, Nat.sub_self, pow_zero, inv_one, one_smul, one_mul]
  rw [sum_planeWaveField]
  congr 1
  ext μ
  rw [fibreAverage, Finset.sum_apply, Blocks.two_half_add_one S.odd_L]

/-- **The minimiser `A_*` on the fine lattice** (the proof of Supplement
`S-lem:alias-summability`(ii)): `A_*(μ, x) = Σ_{m ∈ box r} â_{*,μ}(m) e^{i(p+2πm)·x}`,
`2r + 1 = L^k`, with the amplitudes `â_*` of `aliasMinimiser` at the aliases of the momentum `p` of
the label `q` of `T^{(k)}`.  It satisfies the constraint `Q_k A = c e^{ip·y}`
(`levelAverage_aliasMinimiserField_self`), and its amplitudes minimise `⟨∂A, ∂A⟩` on the fibre
(`isLeast_fibreEnergy`), so that `A_*` minimises `⟨∂A, ∂A⟩` among all the complex fields of the
fine lattice with `Q_k A = c e^{ip·y}`, for `q ≠ 0`
(`Scales.isMinOn_curvatureEnergy_aliasMinimiserField`, in `Core/FineMinimiser.lean`).  It has the
curvature of every other minimiser, `H_k B` for `B = c e^{ip·y}` among them
(`S-lem:alias-summability`(i), `bondCurvature_eq_of_isMinOn`). -/
def aliasMinimiserField (k : ℕ) (q : Site (S.cellNum k)) (c : Fin 4 → ℂ) :
    Fin 4 × Site S.size → ℂ :=
  aliasField (Blocks.half S.L k) S.size q (aliasMinimiser (Blocks.half S.L k) (momentum q) c)

/-- **The transform of the minimiser at the label of an alias**: `Â_*(q̃ + Km) = |T^{(0)}| â_*(m)`
for `m ∈ box r`, `2r + 1 = L^k`. -/
theorem bondTransform_aliasMinimiserField_aliasLabel (hk : k ≤ S.mT + S.k)
    (q : Site (S.cellNum k)) (c : Fin 4 → ℂ) {m : Fin 4 → ℤ} (hm : m ∈ box (Blocks.half S.L k)) :
    bondTransform (S.aliasMinimiserField k q c) (aliasLabel S.size q m) =
      ((S.size : ℂ) ^ 4) • aliasMinimiser (Blocks.half S.L k) (momentum q) c m := by
  refine bondTransform_aliasField_aliasLabel ?_ q _ hm
  rw [Blocks.two_half_add_one S.odd_L, S.L_pow_mul_cellNum hk]

/-- **The minimiser has the average `B`**, `Q_k A_* = c e^{ip·y}`, for a label `q ≠ 0` of `T^{(k)}`
(the proof of Supplement `S-lem:alias-summability`(ii); `fibreAverage_aliasMinimiser`). -/
theorem levelAverage_aliasMinimiserField_self (hk : k ≤ S.mT + S.k) {q : Site (S.cellNum k)}
    (hq : q ≠ 0) (c : Fin 4 → ℂ) :
    S.levelAverage ℂ k hk (S.aliasMinimiserField k q c) = planeWaveField q c := by
  rw [aliasMinimiserField, levelAverage_aliasField_self,
    fibreAverage_aliasMinimiser _ (abs_momentum_le q) (fun h ↦ hq (momentum_eq_zero_iff.1 h))]

/-- **The field of a level is `a_i Q_i A_*`** (Supplement `S-lem:level-sums`,
`V_i = a_i Q_i H_k B`): for `i ≤ k`, the transform `levelField S k i q c` is the transform of
`a_i Q_i A_*`, `a_i = L^{-(k-i)}`, for the minimiser `A_*` (`aliasMinimiserField`) of the plane wave
`B = c e^{ip·y}` of the label `q` of `T^{(k)}`.  The source's `H_k B` differs from `A_*` by a
gradient (see `levelField`). -/
theorem levelField_eq_bondTransform (hi : i ≤ k) (hk : k ≤ S.mT + S.k) (q : Site (S.cellNum k))
    (c : Fin 4 → ℂ) :
    levelField S k i q c = bondTransform ((((S.L : ℝ) ^ (k - i))⁻¹ : ℂ) •
      S.levelAverage ℂ i (hi.trans hk) (S.aliasMinimiserField k q c)) := by
  funext θ μ
  rw [bondTransform_smul, aliasMinimiserField, S.levelAverage_aliasField hi hk, Pi.smul_apply,
    Pi.smul_apply, bondTransform_sum_planeWaveField, levelField]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  push_cast
  ring

/-- **The field of a level in position space**: `V_i = a_i Q_i A_*`, the field of the transform
`levelField S k i q c` (`levelField_eq_bondTransform`). -/
theorem bondField_levelField (hi : i ≤ k) (hk : k ≤ S.mT + S.k) (q : Site (S.cellNum k))
    (c : Fin 4 → ℂ) :
    bondField (levelField S k i q c) = (((S.L : ℝ) ^ (k - i))⁻¹ : ℂ) •
      S.levelAverage ℂ i (hi.trans hk) (S.aliasMinimiserField k q c) := by
  rw [S.levelField_eq_bondTransform hi hk, bondField_bondTransform]

end Scales

end WilsonLoop

end CoreLean
