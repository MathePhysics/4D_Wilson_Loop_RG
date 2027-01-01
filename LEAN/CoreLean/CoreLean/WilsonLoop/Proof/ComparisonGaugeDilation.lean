module

public import CoreLean.WilsonLoop.Core.ScalesDilation
public import CoreLean.WilsonLoop.Proof.ComparisonBoxGauge

/-!
# The gauge near a group for a field read at other scales — [WL] `lem:background-gauge`

A background of an earlier order is critical in the units in which its last scale is `1`, while a
group of a later step and its plaquettes are given on the fine lattice of the current scales.  The
two scales read the same fine lattice (`Scales.IsDilation`).  This file states the gauge estimate
of [WL] `prop:new-deviation` for a group on the fine lattice of `S` and a field on that lattice
which is critical on the torus in the reading `T`.  The group, the set `𝒬⁺`, the gauge
transformation and the form stay on the lattice of `S`; only the spacing in the estimates is that
of `T`.

## Main statements

* `Scales.IsDilation.spacing_eq_spacing_mul`: `a_i = a_{k'} a'_i`, the spacing of the first reading
  from that of the second.
* `InsertionGroup.exists_gauge_data_of_dilation`: the gauge data of
  `InsertionGroup.exists_gauge_data_of_mul_lt` for a field critical in the second reading.

## Implementation notes

* The sizes of the two fine lattices agree only propositionally.  The proof first replaces the size
  of the lattice of the group by a variable, on which the group, the loops and the field depend.
  The equality of the sizes is then eliminated at once, and no group or loop is transported.
* The domains are those of the torus of order `k'` (`DomainSeq.torus`), the top torus of `T`, on
  the full support.  For other domains in one reading, see
  `InsertionGroup.exists_gauge_data_of_mul_lt`.
* The side `s = L^{k'}` of the unit cubes and the width of the grid are those of the second reading.

## References

* [WL] `lem:background-gauge`, `eq:background-gauge`, `prop:new-deviation`,
  `eq:local-field-size`, `eq:space-of-step` (the units of a scale).
* Core, `def:lattices`.
-/

@[expose] public section

open Finset CoreLean.RetainedGauge CoreLean.RetainedVariational CoreLean.Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The spacings of the first reading from those of the second**: `a_i = a_{k'} a'_i`, where `k'`
is the last scale of the second reading, whose spacing there is `a'_{k'} = 1`. -/
theorem Scales.IsDilation.spacing_eq_spacing_mul {S T : Scales} (δ : S.IsDilation T) (i : ℕ) :
    S.spacing i = S.spacing T.k * T.spacing i := by
  have hT : T.spacing T.k = 1 := by simp [Scales.spacing]
  have h := δ.spacing_div_spacing i T.k
  rw [hT, div_one] at h
  rw [h, mul_div_cancel₀ _ (S.spacing_pos T.k).ne']

namespace InsertionGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] {e R m R₂ M s l : ℕ} [NeZero R] [NeZero l]

/-- The gauge data of `exists_gauge_data_of_mul_lt` for a group on a lattice whose size `d` is only
propositionally that of the scales `T`, for a field critical on the top torus of `T`. -/
private theorem exists_gauge_data_of_size_eq {T : Scales} {he : e ≤ T.mT} {d : ℕ} [NeZero d]
    (hd : d = T.size) (V : Data G T) (U : GField G d)
    {r a₀ a₁ B₃ : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {g : CubeGrid d}
    {κ : Type*} [DecidableEq κ] [Finite κ] {γ : κ → List (Bond d)} {h : s * l = d}
    {ℓ : κ → Loop l} {Λ : ℝ} {a : ℕ} (A : InsertionGroup g γ) (p : κ × ℕ) (ρ : ℕ)
    (hK : RetainedSupportOrbitAtCutoffs hG T.L m R₂ a₀ a₁ B₃)
    (hc : a₀ ≤ regAvgSmallConst G r T.L) (ha₁ : a₁ ≤ a₀) (hB : 0 ≤ B₃)
    (hL : 11 ≤ T.L) (hk : 1 ≤ T.k) (hm : 2 ≤ m) (hR₂ : 1 ≤ R₂) (hRM : T.L * R₂ * T.L ^ m ≤ M)
    (hcrit : IsCritical hr (DomainSeq.torus T e he R T.k le_rfl) univ hG a₀ V
      (SupportField.restrict univ (U.cast hd)))
    (hM : M = T.L ^ e) (hs : s = T.L ^ T.k) (hside : g.side = M * s)
    (hρ : 2 * (s + ρ) ≤ M * s) (hγ : IsStepLoops γ s l h ℓ Λ a)
    (hA : A.Embeds M (boxConstant * M) l) (hp : p ∈ A.traversals M) :
    ∃ (Q : Finset (Site d)) (b : ℕ),
      Q ⊆ A.comparisonRegion M (boxConstant * M) p ∧
      b ≤ 2 * (boxConstant * M * (A.reachIndex M (boxConstant * M) p + 1)) + 1 + 2 * M ∧
      ∀ H r₀ x : ℝ, B₃ ≤ H → 0 < H → r₀ ≤ H * (a₁ * R₂ * (T.L ^ m : ℕ)) →
        x = H * b * ((s : ℝ) ^ 2 * maxPlaqDev U (plaquettesMeeting Q)) → x < r₀ →
        ∃ (u : GaugeTransform G.carrier d) (F : Form1 N d),
          (∀ μ y, F μ y ∈ G.lie) ∧
          (∀ j ∈ bondsIn (A.dependenceSet ρ),
            (u • U).toConfig j.1 j.2 = expU (Complex.I • ((T.spacing 0 : ℂ) • F j.1 j.2)) ∧
            ‖F j.1 j.2‖ ≤ x ∧ ‖current (T.spacing 0 : ℂ) hG U.toConfig j.1 j.2‖ ≤ x) ∧
          ∀ y ∈ A.dependenceSet ρ, ∀ i, ‖gradU (T.spacing 0 : ℂ) 1 F i y‖ ≤ x := by
  subst hd
  exact A.exists_gauge_data_of_mul_lt (DomainSeq.torus T e he R T.k le_rfl) univ V U hr hG p ρ hK
    hc ha₁ hB hL hk hm hR₂ hRM DomainSeq.hasCollar_univ hcrit hM hs hside hρ hγ hA hp
    ((subset_univ _).trans_eq (DomainSeq.torus_Ω_of_le le_rfl).symm)

/-- **The gauge near a group for a field critical in another reading of the lattice**
([WL] `prop:new-deviation`, the case `x < c_an ᾱ` of the proof; `lem:background-gauge`).  Let `T`
read the fine lattice of `S` in other units, let `U` be a field on that lattice which is critical
on the top torus of `T`, and let `A` be a group on the lattice of `S` which embeds in the torus, on
the grid of the side `M s`, `M = L^e`, `s = L^{k'}`, where `k'` is the order of `T`.  There are a
subset `Q` of the comparison region of `A` at the traversal `p` and a number
`b ≤ 2 R_t + 1 + 2M` such that, for `H ≥ B₃` positive, `r₀ ≤ H a₁ R₂ L^m` and
`x = H b s² max_p |U(∂p) - 1|` over the plaquettes meeting `Q` (`eq:local-field-size`), if
`x < r₀`, there are a gauge transformation `u` and a `𝔤`-valued form `F` with `U^u = e^{iξF}` on
the bonds of the dependence set of `A`, and `F`, its differences and the current of `U` are bounded
there by `x`.  Here `ξ = L^{-k'}` is the fine spacing of `T`, and that of `S` is `a_{k'} ξ`.

The set `Q` and the side `b` do not depend on `H`, `r₀` and `x`.  The bound on `b` includes the
`1 + 2M` of the alignment of the cube with the grid.  As in `exists_gauge_data_of_mul_lt`, the bound
on the current comes from `b B₃ E`, not from the `2 B₃ E` of `eq:background-gauge`. -/
theorem exists_gauge_data_of_dilation {S T : Scales} (δ : S.IsDilation T) {he : e ≤ T.mT}
    (V : Data G T) (U : GField G S.size)
    {r a₀ a₁ B₃ : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {g : CubeGrid S.size}
    {κ : Type*} [DecidableEq κ] [Finite κ] {γ : κ → List (Bond S.size)} {h : s * l = S.size}
    {ℓ : κ → Loop l} {Λ : ℝ} {a : ℕ} (A : InsertionGroup g γ) (p : κ × ℕ) (ρ : ℕ)
    (hK : RetainedSupportOrbitAtCutoffs hG S.L m R₂ a₀ a₁ B₃)
    (hc : a₀ ≤ regAvgSmallConst G r S.L) (ha₁ : a₁ ≤ a₀) (hB : 0 ≤ B₃)
    (hL : 11 ≤ S.L) (hk : 1 ≤ T.k) (hm : 2 ≤ m) (hR₂ : 1 ≤ R₂) (hRM : S.L * R₂ * S.L ^ m ≤ M)
    (hcrit : IsCritical hr (DomainSeq.torus T e he R T.k le_rfl) univ hG a₀ V
      (SupportField.restrict univ (U.cast δ.size_eq)))
    (hM : M = S.L ^ e) (hs : s = S.L ^ T.k) (hside : g.side = M * s)
    (hρ : 2 * (s + ρ) ≤ M * s) (hγ : IsStepLoops γ s l h ℓ Λ a)
    (hA : A.Embeds M (boxConstant * M) l) (hp : p ∈ A.traversals M) :
    S.spacing 0 = S.spacing T.k * T.spacing 0 ∧
    ∃ (Q : Finset (Site S.size)) (b : ℕ),
      Q ⊆ A.comparisonRegion M (boxConstant * M) p ∧
      b ≤ 2 * (boxConstant * M * (A.reachIndex M (boxConstant * M) p + 1)) + 1 + 2 * M ∧
      ∀ H r₀ x : ℝ, B₃ ≤ H → 0 < H → r₀ ≤ H * (a₁ * R₂ * (S.L ^ m : ℕ)) →
        x = H * b * ((s : ℝ) ^ 2 * maxPlaqDev U (plaquettesMeeting Q)) → x < r₀ →
        ∃ (u : GaugeTransform G.carrier S.size) (F : Form1 N S.size),
          (∀ μ y, F μ y ∈ G.lie) ∧
          (∀ j ∈ bondsIn (A.dependenceSet ρ),
            (u • U).toConfig j.1 j.2 = expU (Complex.I • ((T.spacing 0 : ℂ) • F j.1 j.2)) ∧
            ‖F j.1 j.2‖ ≤ x ∧ ‖current (T.spacing 0 : ℂ) hG U.toConfig j.1 j.2‖ ≤ x) ∧
          ∀ y ∈ A.dependenceSet ρ, ∀ i, ‖gradU (T.spacing 0 : ℂ) 1 F i y‖ ≤ x := by
  rw [← δ.L_eq] at hK hc hL hRM hM hs
  rw [← δ.L_eq]
  exact ⟨δ.spacing_eq_spacing_mul 0, A.exists_gauge_data_of_size_eq δ.size_eq V U hr hG p ρ hK hc
    ha₁ hB hL hk hm hR₂ hRM hcrit hM hs hside hρ hγ hA hp⟩

end InsertionGroup

end CoreLean.WilsonLoop
