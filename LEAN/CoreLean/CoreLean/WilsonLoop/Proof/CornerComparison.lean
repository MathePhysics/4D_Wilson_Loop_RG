module

public import CoreLean.WilsonLoop.Proof.CornerMatch
public import CoreLean.WilsonLoop.Proof.PairedCovers

/-!
# The corner coefficient from short comparisons on common covers

In the proof of [WL] `lem:coefficients`(ii) a cluster at the traversal `b` of the bent path whose
network has diameter less than `|b|` has the same weight as its partner on a line. The bent path
and the line may be read on different sequences of covers. This file therefore compares the
weights of each pair along covers of its own, and passes to the limits in both sequences
(`prop:torus-consistency`(ii)) before the densities are compared.

## Main definitions

* `TorusGasSequence.MatchesShort`: the correspondence of the clusters of size less than `|b|` at
  the traversal `b`, with weights that approach each other on covers tending to infinity.

## Main statements

* `TorusGasSequence.MatchesShort.nonempty_rootMatch_limitGas`: such a correspondence between two
  consistent sequences gives a `ClusterGas.RootMatch` of the limit gases.
* `StepReferenceGases.cornerCoefficient_spec_of_short_comparisons`: the decay of
  `a_{v,w} - k_{v,w}` and the bound on `ζ_{v,w}`.

## Implementation notes

`MatchesShort` pairs every short index at `b`, including those of zero limit weight.
`TorusGasSequence.nonempty_rootMatch_limitGas_of_common_covers_on` also allows a bijection
between just the short indices of nonzero limit weight.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `lem:coefficients`,
  `eq:corner-coefficient`, `eq:corner-coefficient-bound`, `lem:locality`,
  `prop:torus-consistency`, `eq:network-diameter`.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace CoreLean.WilsonLoop

namespace TorusGasSequence

variable {K K' : Type*}

/-- **The correspondence of the short clusters at a traversal** ([WL] `lem:coefficients`(ii),
`lem:locality`(i)): the clusters of `S` at `b` of size less than `|b|` correspond to those of `T`,
with the same number of positions. For each pair there are covers `u m` of `S` and `v m` of `T`,
tending to infinity, on which the difference of the two weights tends to zero. The covers may depend
on the pair, and the two sequences of tori may start from different tori.

The bijection requires a partner for every short index at `b`, even one whose weights are zero
on every torus. To omit indices of zero limit weight, use
`nonempty_rootMatch_limitGas_of_common_covers_on`.

In [WL] the size is the diameter of the network in units of the scale `k`. Clusters of size at least
`|b|` are not compared. At `b = 0` no cluster has size less than `|b|` if the sizes are
nonnegative. -/
def MatchesShort (S : TorusGasSequence K ℤ) (T : TorusGasSequence K' ℤ)
    (b : ℤ) (size : K → ℝ) (size' : K' → ℝ) : Prop :=
  ∃ e : {Γ | b ∈ S.positions Γ ∧ size Γ < (b.natAbs : ℝ)} ≃
      {Γ | b ∈ T.positions Γ ∧ size' Γ < (b.natAbs : ℝ)},
    ∀ Γ : {Γ | b ∈ S.positions Γ ∧ size Γ < (b.natAbs : ℝ)},
      #(S.positions Γ) = #(T.positions (e Γ)) ∧
      ∃ u v : ℕ → ℕ, Tendsto u atTop atTop ∧ Tendsto v atTop atTop ∧
        Tendsto (fun m ↦ S.torusWeight (u m) Γ - T.torusWeight (v m) (e Γ)) atTop (𝓝 0)

/-- Every sequence of reference gases matches itself on the short clusters, on equal covers. -/
theorem MatchesShort.refl (S : TorusGasSequence K ℤ) (b : ℤ) (size : K → ℝ) :
    S.MatchesShort S b size size :=
  ⟨Equiv.refl _, fun _ ↦ ⟨rfl, id, id, tendsto_id, tendsto_id, by simp⟩⟩

/-- Reversing a short comparison in [WL] `lem:coefficients`(ii) exchanges the covers of each
pair and negates the difference of their weights. -/
theorem MatchesShort.symm {S : TorusGasSequence K ℤ} {T : TorusGasSequence K' ℤ}
    {b : ℤ} {size : K → ℝ} {size' : K' → ℝ} (h : S.MatchesShort T b size size') :
    T.MatchesShort S b size' size := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun Γ ↦ ?_⟩
  obtain ⟨hcard, u, v, hu, hv, huv⟩ := he (e.symm Γ)
  rw [e.apply_symm_apply] at hcard huv
  exact ⟨hcard.symm, v, u, hv, hu, by simpa using huv.neg⟩

/-- **A match from common covers on sets of clusters at a traversal** ([WL]
`lem:coefficients`(ii)). The sets must contain all clusters at `b` of size less than `|b|` with
nonzero limit weight. Each pair has the same number of positions and its own sequences of covers
on which the weight difference tends to zero. The resulting match has zero error and any
unmatched cluster of nonzero limit weight at `b` costs at least `c|b|`.

The correspondence and comparison are assumed here (expected from `lem:locality`(i) and
`prop:torus-consistency`), as are torus consistency (expected from `prop:torus-consistency`) and
the costs at `b` for weights nonzero on infinitely many tori (expected from
`eq:network-diameter`). -/
theorem nonempty_rootMatch_limitGas_of_common_covers_on {S : TorusGasSequence K ℤ}
    {T : TorusGasSequence K' ℤ} {b : ℤ} {size : K → ℝ} {size' : K' → ℝ}
    {ε δ : ℕ → ℝ} (hS : S.TorusConsistent ε)
    (hT : T.TorusConsistent δ) {D : K → ℝ} {D' : K' → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hD : ∀ Γ, b ∈ S.positions Γ → (∃ᶠ m in atTop, S.torusWeight m Γ ≠ 0) → c * size Γ ≤ D Γ)
    (hD' : ∀ Γ, b ∈ T.positions Γ → (∃ᶠ m in atTop, T.torusWeight m Γ ≠ 0) →
      c * size' Γ ≤ D' Γ)
    {X : Set K} {Y : Set K'} (e : X ≃ Y)
    (hx : ∀ Γ ∈ X, b ∈ S.positions Γ) (hy : ∀ Γ ∈ Y, b ∈ T.positions Γ)
    (hA : ∀ Γ, b ∈ S.positions Γ → S.limitWeight Γ ≠ 0 → size Γ < (b.natAbs : ℝ) → Γ ∈ X)
    (hB : ∀ Γ, b ∈ T.positions Γ → T.limitWeight Γ ≠ 0 → size' Γ < (b.natAbs : ℝ) → Γ ∈ Y)
    (he : ∀ Γ : X, #(S.positions Γ) = #(T.positions (e Γ)) ∧
      ∃ u v : ℕ → ℕ, Tendsto u atTop atTop ∧ Tendsto v atTop atTop ∧
        Tendsto (fun m ↦ S.torusWeight (u m) Γ - T.torusWeight (v m) (e Γ)) atTop (𝓝 0)) :
    Nonempty (S.limitGas.RootMatch T.limitGas b b D D' (c * b.natAbs) 0) := by
  refine S.nonempty_rootMatch_limitGas_of_limitWeight_eq_on T size size' hc hD hD' e hx hy hA hB
    (fun Γ ↦ (he Γ).1) fun Γ ↦ ?_
  obtain ⟨u, v, hu, hv, huv⟩ := (he Γ).2
  exact hS.limitWeight_eq_of_common_covers hT ⟨b, hx Γ Γ.2⟩ ⟨b, hy (e Γ) (e Γ).2⟩ hu hv huv

/-- **A match of two limit gases from short comparisons on common covers** ([WL]
`lem:coefficients`(ii), with `prop:torus-consistency`(ii)): let the short clusters of two consistent
sequences correspond at `b`, and let `c · size ≤ D` for every cluster at `b` whose weight is nonzero
on infinitely many tori. Then the limit gases match at `b` with the error `0`, up to clusters of
cost at least `c|b|`.

The correspondence `h` is assumed here (expected from `lem:locality`(i) and
`prop:torus-consistency`), as are the consistency `hS`, `hT` (expected from
`prop:torus-consistency`) and the costs `hD`, `hD'` (expected from `eq:network-diameter`). -/
theorem MatchesShort.nonempty_rootMatch_limitGas {S : TorusGasSequence K ℤ}
    {T : TorusGasSequence K' ℤ} {b : ℤ} {size : K → ℝ} {size' : K' → ℝ}
    (h : S.MatchesShort T b size size') {ε δ : ℕ → ℝ} (hS : S.TorusConsistent ε)
    (hT : T.TorusConsistent δ) {D : K → ℝ} {D' : K' → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hD : ∀ Γ, b ∈ S.positions Γ → (∃ᶠ m in atTop, S.torusWeight m Γ ≠ 0) → c * size Γ ≤ D Γ)
    (hD' : ∀ Γ, b ∈ T.positions Γ → (∃ᶠ m in atTop, T.torusWeight m Γ ≠ 0) →
      c * size' Γ ≤ D' Γ) :
    Nonempty (S.limitGas.RootMatch T.limitGas b b D D' (c * b.natAbs) 0) := by
  obtain ⟨e, he⟩ := h
  exact nonempty_rootMatch_limitGas_of_common_covers_on hS hT hc hD hD' e
    (fun _ h ↦ h.1) (fun _ h ↦ h.1)
    (fun _ hb _ hlt ↦ ⟨hb, hlt⟩) (fun _ hb _ hlt ↦ ⟨hb, hlt⟩) he

end TorusGasSequence

/-- **The corner coefficients of a step, from short comparisons on common covers** ([WL]
`lem:coefficients`(ii), `eq:corner-coefficient-bound`): let the bent-path gas of `B_{v,w}` and the
line gases of `ℓ_v` and `ℓ_w` be controlled, with nonnegative costs, and let `c · size ≤ D` with
`c > 0` for every cluster whose weight is nonzero on infinitely many tori. Let the clusters of the
bent path of size less than `|b|` at `b` correspond to those of `ℓ_v` for `b < 0` and to those of
`ℓ_w` for `b ≥ 0` (`TorusGasSequence.MatchesShort`). Then
* `|a_{v,w}(b) - k_{v,w}(b)| ≤ 2C e^{-c|b|}` for every traversal `b`;
* the series of `ζ_{v,w}` converges absolutely;
* `|ζ_{v,w}| ≤ 2C(1 + 2/(e^c - 1))`.

In [WL] the size is the diameter of the network, `D = a°`, `c = 2c^T_E = ν/(64ML)` and
`C = C_{S'} 𝔞_{k+1}`, and the last bound is `C_ζ 𝔞_{k+1}`. Assumed here are
* the torus consistency and the root bound in `hB`, `h₁`, `h₂` (expected from
  `prop:torus-consistency` and `eq:root-bound`);
* the costs `hdB`, `hd₁`, `hd₂` (expected from `eq:network-diameter`);
* the correspondences `hin`, `hout` (expected from `lem:locality`(i) and
  `prop:torus-consistency`). They concern the short clusters only. A long cluster on one of the two
  rays need not have a partner on the line. -/
theorem StepReferenceGases.cornerCoefficient_spec_of_short_comparisons
    {V K K' : Type*} (S : StepReferenceGases V K K') {v w : V}
    {εB ε₁ ε₂ : ℕ → ℝ} {D' : K' → ℝ} {D₁ D₂ : K → ℝ} {c C : ℝ}
    (hc : 0 < c) (h0B : 0 ≤ D') (h0₁ : 0 ≤ D₁) (h0₂ : 0 ≤ D₂)
    (hB : (S.bent v w).Controlled εB D' C) (h₁ : (S.line v).Controlled ε₁ D₁ C)
    (h₂ : (S.line w).Controlled ε₂ D₂ C)
    (sB : K' → ℝ) (s₁ s₂ : K → ℝ)
    (hdB : ∀ Γ, (∃ᶠ m in atTop, (S.bent v w).torusWeight m Γ ≠ 0) → c * sB Γ ≤ D' Γ)
    (hd₁ : ∀ Γ, (∃ᶠ m in atTop, (S.line v).torusWeight m Γ ≠ 0) → c * s₁ Γ ≤ D₁ Γ)
    (hd₂ : ∀ Γ, (∃ᶠ m in atTop, (S.line w).torusWeight m Γ ≠ 0) → c * s₂ Γ ≤ D₂ Γ)
    (hin : ∀ b < 0, (S.bent v w).MatchesShort (S.line v) b sB s₁)
    (hout : ∀ b, 0 ≤ b → (S.bent v w).MatchesShort (S.line w) b sB s₂) :
    (∀ b, ‖S.cornerExcess v w b‖ ≤ 2 * C * Real.exp (-c) ^ b.natAbs) ∧
      Summable (fun b ↦ ‖S.cornerExcess v w b‖) ∧
      ‖S.cornerCoefficient v w‖ ≤ 2 * C * (1 + 2 / (Real.exp c - 1)) := by
  have hy : (1 + Real.exp (-c)) / (1 - Real.exp (-c)) = 1 + 2 / (Real.exp c - 1) := by
    have h1 : Real.exp c - 1 ≠ 0 := (sub_pos.2 (Real.one_lt_exp_iff.2 hc)).ne'
    have h0 : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
    rw [Real.exp_neg]
    field_simp
    ring
  rw [← hy]
  exact S.cornerCoefficient_spec_of_rootMatch hc h0B h0₁ h0₂ hB h₁ h₂
    (fun b hb ↦ (hin b hb).nonempty_rootMatch_limitGas hB.consistent h₁.consistent hc.le
      (fun Γ _ ↦ hdB Γ) fun Γ _ ↦ hd₁ Γ)
    (fun b hb ↦ (hout b hb).nonempty_rootMatch_limitGas hB.consistent h₂.consistent hc.le
      (fun Γ _ ↦ hdB Γ) fun Γ _ ↦ hd₂ Γ)

end CoreLean.WilsonLoop
