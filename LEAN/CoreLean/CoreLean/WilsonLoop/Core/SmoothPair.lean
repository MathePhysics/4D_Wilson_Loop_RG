module

public import CoreLean.CubicCauchy
public import CoreLean.WilsonLoop.Core.PairSpace

/-!
# A pair which is smooth on a cube — Core `def:smooth-pair`

The bounds of the values of the regular sums (Core `sec:regular-values`,
`Continuum Limit Drafts/BALABAN_CORE.tex`) read the terms of the scale `j` at pairs `(𝐔, 𝐉)` which
are, in a gauge, `𝐔 = e^{i a₀ 𝐀}` with a `1`-form `𝐀` of the size `h t` in the unit `a_j`, each
difference gaining a factor `h`, `h = a_j / a_i` the ratio of the scale of the terms to that of the
layer in which the cube lies.  The second entry is in divergence form (`Core/DivergenceForm.lean`)
with respect to the trivial configuration, with the same gain.

## Main definitions

* `IsSmoothPairRep j βd h t β' q u 𝐀 F`: the gauge transformation `u`, the `1`-form `𝐀` and the
  forms `F = (K, ψ, p)` are as in Core `def:smooth-pair` for the pair `q`.
* `IsSmoothPair G j βd h t β' q`: **Core `def:smooth-pair`**, the pair `q` on the bonds of `Q` is
  smooth on `Q` at the scale `j` with the constants `(h, t, β')`.

## Main statements

* `IsSmoothPair.mono`: the conditions are monotone in `h` and in `t`.
* `IsSmoothPair.restrict`: a smooth pair is smooth on the smaller sets.
* `isSmoothPair_gauge_iff`: smoothness is invariant under the gauge transformations with values in
  `G`.
* `isSmoothPair_ofCurrent`: a gauge field with a small and smooth form in a gauge is smooth with its
  current as the second entry, with `K = 0`, `ψ = 0`, `p = J(U^u)`.

## Implementation notes

* **The set `Q`** is any set of sites; the Core takes the image of a cube of `ℝ⁴` on which the
  covering map is injective.  The statements which need this ask it.
* **The components of one index.**  The component `(∇𝐀)_{μν}(x)` and the value `K_{μν}(x)` are read
  at the plaquettes `p_{μν}(x)` of `Q`.  In (S3) the Core bounds the sum of a value of `K` and one
  of `ψ`; at the sites of `Q` at which no plaquette of `Q` is based the bound is that of `ψ` alone.
* The Core has `h, t ∈ (0, 1]` and `β' ∈ (0, β_d]`; these are hypotheses of the statements.

## References

* Core `def:smooth-pair`, `lem:cell-smooth`, `lem:base-smooth`.
-/

@[expose] public section

open Complex Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks

variable {N : ℕ} {S : Scales} {Q Q' : Finset (Site S.size)}

/-- **The representation of a smooth pair** (Core `def:smooth-pair`): for a pair `q = (𝐔, 𝐉)` on the
bonds of `Q`, a gauge transformation `u` with values in `G`, a `1`-form `𝐀` and forms
`F = (K, ψ, p)`, with values in `𝔤^c`, with `𝐔^u = e^{i a₀ 𝐀}` and `Ad_u 𝐉 = ∂^*K + ∂ψ + p` at the
interior bonds of `Q` (`∂^* = D^*_{id}`, `∂ = D_{id}`), and with the bounds (S1)–(S4) at the scale
`j`, where `r = |x − x'|₁ / a_j`. -/
structure IsSmoothPairRep {G : GaugeGroup N} (j : ℕ) (βd h t β' : ℝ) (q : PairOn N Q)
    (u : Site S.size → G.carrier) (A : Form1 N S.size) (F : SecondEntryForms N S.size) : Prop where
  /-- `𝐀` has its values in `𝔤^c`. -/
  A_mem : ∀ b ∈ bondsIn Q, A b.1 b.2 ∈ G.lieC
  /-- `𝐔^u = e^{i a₀ 𝐀}` on the bonds of `Q`. -/
  U_eq : ∀ b, (q.gauge fun x ↦ u x).U b = expU ((I * S.spacing 0) • A b.1.1 b.1.2)
  /-- `Ad_u 𝐉 = ∂^*K + ∂ψ + p` at the interior bonds of `Q`. -/
  isFormOf : F.IsFormOf G (S.spacing 0 : ℂ) 1 Q (q.gauge fun x ↦ u x).J
  /-- (S1) `a_j ‖𝐀‖_∞ ≤ h t`. -/
  norm_A_le : ∀ b ∈ bondsIn Q, S.spacing j * ‖A b.1 b.2‖ ≤ h * t
  /-- (S1) `a_j² ‖∇_{id} 𝐀‖_∞ ≤ h² t`. -/
  norm_grad_le : ∀ x μ ν, plaqCorners x μ ν ⊆ Q →
    S.spacing j ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 μ (A ν) x‖ ≤ h ^ 2 * t
  /-- (S2) `a_j² ‖(∇_{id} 𝐀)(x') − (∇_{id} 𝐀)(x)‖ ≤ 2 h^{2+β'} t r^{β'}`. -/
  norm_grad_sub_le : ∀ x x' μ ν, plaqCorners x μ ν ⊆ Q → plaqCorners x' μ ν ⊆ Q →
    S.spacing j ^ 2 *
        ‖Dfw (S.spacing 0 : ℂ) 1 μ (A ν) x' - Dfw (S.spacing 0 : ℂ) 1 μ (A ν) x‖ ≤
      2 * h ^ (2 + β') * t * ((d1 x x' : ℝ) / S.L ^ j) ^ β'
  /-- (S3) `a_j² ‖K‖_∞ + a_j² ‖ψ‖_∞ ≤ h² t`. -/
  norm_K_add_norm_ψ_le : ∀ x μ ν, plaqCorners x μ ν ⊆ Q → ∀ y ∈ Q,
    S.spacing j ^ 2 * ‖F.K μ ν x‖ + S.spacing j ^ 2 * ‖F.ψ y‖ ≤ h ^ 2 * t
  /-- (S3) `a_j² ‖ψ‖_∞ ≤ h² t`, also when `Q` has no plaquettes. -/
  norm_ψ_le : ∀ y ∈ Q, S.spacing j ^ 2 * ‖F.ψ y‖ ≤ h ^ 2 * t
  /-- (S3) `a_j² ‖K(x') − K(x)‖ + a_j² ‖ψ(x') − ψ(x)‖ ≤ 2 h^{2+β_d} t r^{β_d}`. -/
  norm_K_sub_add_norm_ψ_sub_le : ∀ x x' μ ν, plaqCorners x μ ν ⊆ Q → plaqCorners x' μ ν ⊆ Q →
    S.spacing j ^ 2 * ‖F.K μ ν x' - F.K μ ν x‖ + S.spacing j ^ 2 * ‖F.ψ x' - F.ψ x‖ ≤
      2 * h ^ (2 + βd) * t * ((d1 x x' : ℝ) / S.L ^ j) ^ βd
  /-- (S3) `a_j² ‖ψ(x') − ψ(x)‖ ≤ 2 h^{2+β_d} t r^{β_d}` at all sites of `Q`. -/
  norm_ψ_sub_le : ∀ x ∈ Q, ∀ x' ∈ Q, S.spacing j ^ 2 * ‖F.ψ x' - F.ψ x‖ ≤
    2 * h ^ (2 + βd) * t * ((d1 x x' : ℝ) / S.L ^ j) ^ βd
  /-- (S4) `a_j³ ‖p‖_∞ ≤ h³ t` at the interior bonds of `Q`. -/
  norm_p_le : ∀ b ∈ innerBondsIn Q, S.spacing j ^ 3 * ‖F.p b.1 b.2‖ ≤ h ^ 3 * t

/-- **A pair which is smooth on `Q`** at the scale `j` with the constants `(h, t, β')` (Core
`def:smooth-pair`): it has a gauge transformation with values in `G` and forms with the bounds
(S1)–(S4) (`IsSmoothPairRep`).  The number `β_d` is the Hölder exponent of the second entries of
the spaces of pairs. -/
def IsSmoothPair (G : GaugeGroup N) (j : ℕ) (βd h t β' : ℝ) (q : PairOn N Q) : Prop :=
  ∃ (u : Site S.size → G.carrier) (A : Form1 N S.size) (F : SecondEntryForms N S.size),
    IsSmoothPairRep j βd h t β' q u A F

variable {G : GaugeGroup N} {j : ℕ} {βd h h' t t' β' : ℝ} {q : PairOn N Q}

namespace IsSmoothPairRep

variable {u : Site S.size → G.carrier} {A : Form1 N S.size} {F : SecondEntryForms N S.size}

/-- The conditions of Core `def:smooth-pair` are monotone in `h` and in `t`. -/
theorem mono (H : IsSmoothPairRep j βd h t β' q u A F) (hh : 0 ≤ h) (hh' : h ≤ h') (ht : 0 ≤ t)
    (ht' : t ≤ t') (hβd : 0 ≤ βd) (hβ' : 0 ≤ β') : IsSmoothPairRep j βd h' t' β' q u A F := by
  have hh₀ := hh.trans hh'
  exact
  { A_mem := H.A_mem
    U_eq := H.U_eq
    isFormOf := H.isFormOf
    norm_A_le := fun b hb ↦ (H.norm_A_le b hb).trans (by gcongr)
    norm_grad_le := fun x μ ν hx ↦ (H.norm_grad_le x μ ν hx).trans (by gcongr)
    norm_grad_sub_le := fun x x' μ ν hx hx' ↦ (H.norm_grad_sub_le x x' μ ν hx hx').trans (by gcongr)
    norm_K_add_norm_ψ_le := fun x μ ν hx y hy ↦
      (H.norm_K_add_norm_ψ_le x μ ν hx y hy).trans (by gcongr)
    norm_ψ_le := fun y hy ↦ (H.norm_ψ_le y hy).trans (by gcongr)
    norm_K_sub_add_norm_ψ_sub_le := fun x x' μ ν hx hx' ↦
      (H.norm_K_sub_add_norm_ψ_sub_le x x' μ ν hx hx').trans (by gcongr)
    norm_ψ_sub_le := fun x hx x' hx' ↦ (H.norm_ψ_sub_le x hx x' hx').trans (by gcongr)
    norm_p_le := fun b hb ↦ (H.norm_p_le b hb).trans (by gcongr) }

/-- The representation of a smooth pair restricts to the smaller sets. -/
theorem restrict (H : IsSmoothPairRep j βd h t β' q u A F) (hQ : Q' ⊆ Q) :
    IsSmoothPairRep j βd h t β' (q.restrict hQ) u A F where
  A_mem b hb := H.A_mem b (bondsIn_mono hQ hb)
  U_eq b := H.U_eq ⟨b, bondsIn_mono hQ b.2⟩
  isFormOf := H.isFormOf.restrict hQ
  norm_A_le b hb := H.norm_A_le b (bondsIn_mono hQ hb)
  norm_grad_le x μ ν hx := H.norm_grad_le x μ ν (hx.trans hQ)
  norm_grad_sub_le x x' μ ν hx hx' := H.norm_grad_sub_le x x' μ ν (hx.trans hQ) (hx'.trans hQ)
  norm_K_add_norm_ψ_le x μ ν hx y hy := H.norm_K_add_norm_ψ_le x μ ν (hx.trans hQ) y (hQ hy)
  norm_ψ_le y hy := H.norm_ψ_le y (hQ hy)
  norm_K_sub_add_norm_ψ_sub_le x x' μ ν hx hx' :=
    H.norm_K_sub_add_norm_ψ_sub_le x x' μ ν (hx.trans hQ) (hx'.trans hQ)
  norm_ψ_sub_le x hx x' hx' := H.norm_ψ_sub_le x (hQ hx) x' (hQ hx')
  norm_p_le b hb := H.norm_p_le b (innerBondsIn_mono hQ hb)

/-- The representation of a gauge transform of a pair: the same forms, with the transformation
`u v⁻¹`. -/
theorem gauge (H : IsSmoothPairRep j βd h t β' q u A F) (v : Site S.size → G.carrier) :
    IsSmoothPairRep j βd h t β' (q.gauge fun x ↦ v x) (u * v⁻¹) A F := by
  have e : (q.gauge fun x ↦ v x).gauge (fun x ↦ ((u * v⁻¹) x : G.carrier)) =
      q.gauge fun x ↦ u x := by
    rw [PairOn.gauge_gauge]
    congr 1
    funext x
    simp
  exact { H with U_eq := by rw [e]; exact H.U_eq, isFormOf := by rw [e]; exact H.isFormOf }

end IsSmoothPairRep

namespace IsSmoothPair

/-- **The conditions are monotone in `h`** (the remark after Core `def:smooth-pair`), and in `t`. -/
theorem mono (H : IsSmoothPair G j βd h t β' q) (hh : 0 ≤ h) (hh' : h ≤ h') (ht : 0 ≤ t)
    (ht' : t ≤ t') (hβd : 0 ≤ βd) (hβ' : 0 ≤ β') : IsSmoothPair G j βd h' t' β' q :=
  let ⟨u, A, F, H⟩ := H
  ⟨u, A, F, H.mono hh hh' ht ht' hβd hβ'⟩

/-- A smooth pair is smooth on the smaller sets. -/
theorem restrict (H : IsSmoothPair G j βd h t β' q) (hQ : Q' ⊆ Q) :
    IsSmoothPair G j βd h t β' (q.restrict hQ) :=
  let ⟨u, A, F, H⟩ := H
  ⟨u, A, F, H.restrict hQ⟩

end IsSmoothPair

/-- **Smoothness is invariant under the gauge transformations with values in `G`.** -/
theorem isSmoothPair_gauge_iff (v : Site S.size → G.carrier) :
    IsSmoothPair G j βd h t β' (q.gauge fun x ↦ v x) ↔ IsSmoothPair G j βd h t β' q := by
  refine ⟨fun ⟨u, A, F, H⟩ ↦ ?_, fun ⟨u, A, F, H⟩ ↦ ⟨_, A, F, H.gauge v⟩⟩
  have e : (q.gauge fun x ↦ v x).gauge (fun x ↦ ((v⁻¹ : Site S.size → G.carrier) x : G.carrier)) =
      q := by
    rw [PairOn.gauge_gauge]
    convert q.gauge_one using 2
    funext x
    simp
  exact ⟨_, A, F, e ▸ H.gauge v⁻¹⟩

/-- **A gauge field with a small and smooth form in a gauge is smooth with its current as the second
entry** (the remark after Core `def:smooth-pair`): for a configuration `U` with values in `G^c` and
a gauge transformation `u` with values in `G` with `U^u = e^{i a₀ A}` on the bonds of `Q`, where `A`
has the bounds (S1) and (S2), and with `a_j³ ‖J(U^u)‖ ≤ h³ t` at the interior bonds of `Q`, the
pair `(U, J(U))` is smooth on `Q`, with `K = 0`, `ψ = 0` and `p = J(U^u)`. -/
theorem isSmoothPair_ofCurrent [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hG : G.LieInput) {U : Config N S.size}
    (hU : ∀ μ x, U μ x ∈ G.complexified) (u : Site S.size → G.carrier) {A : Form1 N S.size}
    (hh : 0 ≤ h) (ht : 0 ≤ t) (hA_mem : ∀ b ∈ bondsIn Q, A b.1 b.2 ∈ G.lieC)
    (hUA : ∀ b ∈ bondsIn Q,
      U.gauge (fun x ↦ u x) b.1 b.2 = expU ((I * S.spacing 0) • A b.1 b.2))
    (hA : ∀ b ∈ bondsIn Q, S.spacing j * ‖A b.1 b.2‖ ≤ h * t)
    (hgrad : ∀ x μ ν, plaqCorners x μ ν ⊆ Q →
      S.spacing j ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 μ (A ν) x‖ ≤ h ^ 2 * t)
    (hgrad_sub : ∀ x x' μ ν, plaqCorners x μ ν ⊆ Q → plaqCorners x' μ ν ⊆ Q →
      S.spacing j ^ 2 *
          ‖Dfw (S.spacing 0 : ℂ) 1 μ (A ν) x' - Dfw (S.spacing 0 : ℂ) 1 μ (A ν) x‖ ≤
        2 * h ^ (2 + β') * t * ((d1 x x' : ℝ) / S.L ^ j) ^ β')
    (hJ : ∀ b ∈ innerBondsIn Q, S.spacing j ^ 3 *
      ‖current (S.spacing 0 : ℂ) hG (U.gauge fun x ↦ u x) b.1 b.2‖ ≤ h ^ 3 * t) :
    IsSmoothPair G j βd h t β' (PairOn.ofCurrent (S.spacing 0 : ℂ) hG Q U) := by
  refine ⟨u, A, .ofP (current (S.spacing 0 : ℂ) hG (U.gauge fun x ↦ u x)), ?_⟩
  have hu : ∀ x, (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) ∈ G.complexified := fun x ↦
    G.carrier_le_complexified (u x).2
  have hR : ∀ x x' : Site S.size, 0 ≤ 2 * h ^ (2 + βd) * t * ((d1 x x' : ℝ) / S.L ^ j) ^ βd :=
    fun x x' ↦ by positivity
  refine
    { A_mem := hA_mem
      U_eq := fun b ↦ hUA b b.2
      isFormOf := ?_
      norm_A_le := hA
      norm_grad_le := hgrad
      norm_grad_sub_le := hgrad_sub
      norm_K_add_norm_ψ_le := fun x μ ν _ y _ ↦ by simpa using by positivity
      norm_ψ_le := fun y _ ↦ by simpa using by positivity
      norm_K_sub_add_norm_ψ_sub_le := fun x x' μ ν _ _ ↦ by simpa using hR x x'
      norm_ψ_sub_le := fun x _ x' _ ↦ by simpa using hR x x'
      norm_p_le := hJ }
  rw [← PairOn.ofCurrent_gauge _ hG U hu]
  exact SecondEntryForms.isFormOf_ofP (fun b _ ↦ current_mem _ hG (fun μ x ↦
    G.complexified.mul_mem (G.complexified.mul_mem (hu _) (hU μ x))
      (G.complexified.inv_mem (hu _))) _ _) fun _ _ ↦ rfl

end WilsonLoop

end CoreLean
