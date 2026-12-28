module

public import CoreLean.DA3
public import CoreLean.LAConstituents
public import CoreLean.LAPhiBoxTransport
public import CoreLean.UnitLatticeIVIsoPairs

@[expose] public section

/-! # The constituents of the second kind under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "constituents of the first two kinds: ... `β_j`,
`N_t`, `φ_j = 1` on `Y` agree". A constituent of the second kind is `−β∫₀¹ D_a(t) dt` with
`D_a(t) = ∂_τ 𝒜(w, e^{iη(t + τζ)H}𝐔)|_{τ=0}` (`KAction`, `Da`, `zform`). For a carried form `H`, cut-offs `ζ` and
weights `w` agreeing at the corresponding sites near `𝐞⁻¹Z`, and configurations agreeing on the boxes of the radius `4`,
the moved forms `(t + τζ)H` are carried (`zform_carried`), so the weighted actions of the two settings differ by a
constant in `τ` (`actionWDiff_carried`) and their derivatives at `0` agree (`Da_carried`); hence the constituents agree
(`KAction_carried`).
* `zform_carried`, `Da_carried`, `KAction_carried`, `KAction_carried_S` (the walk indices of the steps `S`, `S'`). -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal SequenceOperators SequenceIndex
  BlockFormDirichlet.LayerBump LatticePaths

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N] {Z : Set (Tor (ellT G.T.L G.T.mT))}

/-- **The moved forms `(t + τζ)H` of a carried form are carried.** -/
lemma zform_carried {H : Form1 N (SequenceAverages.N0 G.T)} {H' : Form1 N (SequenceAverages.N0 G.T')}
    (hH : G.Carried Z H H') (ζ : Site (SequenceAverages.N0 G.T) → ℝ) (ζ' : Site (SequenceAverages.N0 G.T') → ℝ)
    (hζ : ∀ z ∈ G.T.ef ⁻¹' Z, ζ' (G.τ.map z) = ζ z) (t τ : ℂ) :
    G.Carried Z (DirectAction.zform t τ ζ H) (DirectAction.zform t τ ζ' H') := by
  refine ⟨fun z hz μ => ?_, fun μ y hy => ?_, fun μ z hz => ?_⟩
  · show (t + τ * (ζ' (G.τ.map z) : ℂ)) • H' (G.τ.σ μ) (G.τ.map z) = (t + τ * (ζ z : ℂ)) • H μ z
    rw [hH.1 z hz μ]
    by_cases hzZ : z ∈ G.T.ef ⁻¹' Z
    · rw [hζ z hzZ]
    · rw [hH.2.2 μ z hzZ, smul_zero, smul_zero]
  · have h' : H' μ y ≠ 0 := by
      intro h0; apply hy
      show (t + τ * (ζ' y : ℂ)) • H' μ y = 0
      rw [h0, smul_zero]
    exact hH.2.1 μ y h'
  · show (t + τ * (ζ z : ℂ)) • H μ z = 0
    rw [hH.2.2 μ z hz, smul_zero]

/-- **The derivatives `D_a(t)` agree** for carried forms (see the module documentation). -/
lemma Da_carried (η : ℝ) (hZX : G.T.ef ⁻¹' Z ⊆ G.X) {V : Config N (SequenceAverages.N0 G.T)}
    {V' : Config N (SequenceAverages.N0 G.T')} (h : BoxAgree4 G Z V V') {H : Form1 N (SequenceAverages.N0 G.T)}
    {H' : Form1 N (SequenceAverages.N0 G.T')} (hH : G.Carried Z H H') (wt : Site (SequenceAverages.N0 G.T) → ℝ)
    (wt' : Site (SequenceAverages.N0 G.T') → ℝ)
    (hwt : ∀ z ∈ G.T.ef ⁻¹' Z, ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ 1) → wt' (G.τ.map (ofs z v)) = wt (ofs z v))
    (ζ : Site (SequenceAverages.N0 G.T) → ℝ) (ζ' : Site (SequenceAverages.N0 G.T') → ℝ)
    (hζ : ∀ z ∈ G.T.ef ⁻¹' Z, ζ' (G.τ.map z) = ζ z) (t : ℂ) :
    DirectAction.Da η wt' V' H' ζ' t = DirectAction.Da η wt V H ζ t := by
  unfold DirectAction.Da
  have hdiff : ∀ τ : ℂ, actionW wt' (expMul (η : ℂ) (DirectAction.zform t τ ζ' H') V') =
      actionW wt (expMul (η : ℂ) (DirectAction.zform t τ ζ H) V) + (actionW wt' V' - actionW wt V) := fun τ => by
    have e := actionWDiff_carried (η : ℂ) hZX h (zform_carried hH ζ ζ' hζ t τ) wt wt' hwt
    linear_combination e
  have hfun : (fun τ : ℂ => actionW wt' (expMul (η : ℂ) (DirectAction.zform t τ ζ' H') V')) =
      fun τ => actionW wt (expMul (η : ℂ) (DirectAction.zform t τ ζ H) V) + (actionW wt' V' - actionW wt V) :=
    funext hdiff
  rw [hfun, deriv_add_const]

/-- **The constituents of the second kind agree** (see the module documentation). -/
lemma KAction_carried {n : ℕ} (β : ℝ) (hZX : G.T.ef ⁻¹' Z ⊆ G.X) {V : Config N (SequenceAverages.N0 G.T)}
    {V' : Config N (SequenceAverages.N0 G.T')} (h : BoxAgree4 G Z V V') {H : Form1 N (SequenceAverages.N0 G.T)}
    {H' : Form1 N (SequenceAverages.N0 G.T')} (hH : G.Carried Z H H') (φ : Site (SequenceAverages.N0 G.T) → ℝ)
    (φ' : Site (SequenceAverages.N0 G.T') → ℝ) (j : ℕ) (z : Site (SequenceAverages.N0 G.T))
    (z' : Site (SequenceAverages.N0 G.T')) (i : RetainedSmallField.GIdx G.T n)
    (i' : RetainedSmallField.GIdx G.T' n)
    (hwt : ∀ x ∈ G.T.ef ⁻¹' Z, ∀ v : Fin 4 → ℤ, (∀ k, |v k| ≤ 1) →
      φ' (G.τ.map (ofs x v)) * hBase G.T'.L j z' (G.τ.map (ofs x v)) = φ (ofs x v) * hBase G.T.L j z (ofs x v))
    (hζ : ∀ x ∈ G.T.ef ⁻¹' Z, RetainedSmallField.zetaSite i' (G.τ.map x) = RetainedSmallField.zetaSite i x) :
    RetainedSmallField.KAction β φ' j z' i' V' H' = RetainedSmallField.KAction β φ j z i V H := by
  unfold RetainedSmallField.KAction
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have ha : SequenceAverages.a0 G.T' = SequenceAverages.a0 G.T := a0_eq_real
  rw [ha]
  exact Da_carried _ hZX h hH _ _ hwt _ _ hζ (t : ℂ)

/-- **The constituents of the second kind agree**, for the walk indices of the step sequences `S`, `S'` (the constituents
of `def:constituents`). -/
lemma KAction_carried_S {n : ℕ} (β : ℝ) (hZX : G.T.ef ⁻¹' Z ⊆ G.X) {V : Config N (SequenceAverages.N0 G.T)}
    {V' : Config N (SequenceAverages.N0 G.T')} (h : BoxAgree4 G Z V V') {H : Form1 N (SequenceAverages.N0 G.T)}
    {H' : Form1 N (SequenceAverages.N0 G.T')} (hH : G.Carried Z H H') (φ : Site (SequenceAverages.N0 G.T) → ℝ)
    (φ' : Site (SequenceAverages.N0 G.T') → ℝ) (j : ℕ) (z : Site (SequenceAverages.N0 G.T))
    (z' : Site (SequenceAverages.N0 G.T')) (i : RetainedSmallField.GIdx G.S n)
    (i' : RetainedSmallField.GIdx G.S' n)
    (hwt : ∀ x ∈ G.T.ef ⁻¹' Z, ∀ v : Fin 4 → ℤ, (∀ k, |v k| ≤ 1) →
      φ' (G.τ.map (ofs x v)) * hBase G.T'.L j z' (G.τ.map (ofs x v)) = φ (ofs x v) * hBase G.T.L j z (ofs x v))
    (hζ : ∀ x ∈ G.T.ef ⁻¹' Z, RetainedSmallField.zetaSite (S := G.S') i' (G.τ.map x) =
      RetainedSmallField.zetaSite (S := G.S) i x) :
    RetainedSmallField.KAction (S := G.S') β φ' j z' i' V' H' = RetainedSmallField.KAction (S := G.S) β φ j z i V H := by
  unfold RetainedSmallField.KAction
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have ha : SequenceAverages.a0 G.T' = SequenceAverages.a0 G.T := a0_eq_real
  show DirectAction.Da (SequenceAverages.a0 G.T') (fun x => φ' x * hBase G.T'.L j z' x) V' H'
      (RetainedSmallField.zetaSite (S := G.S') i') (t : ℂ) =
    DirectAction.Da (SequenceAverages.a0 G.T) (fun x => φ x * hBase G.T.L j z x) V H
      (RetainedSmallField.zetaSite (S := G.S) i) (t : ℂ)
  rw [ha]
  exact Da_carried _ hZX h hH _ _ hwt _ _ hζ (t : ℂ)

end WGrid
end GridMaps
end CoreLean
