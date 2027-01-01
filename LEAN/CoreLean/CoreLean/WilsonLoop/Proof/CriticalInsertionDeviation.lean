module

public import CoreLean.WilsonLoop.Proof.ComparisonBoxGauge
public import CoreLean.WilsonLoop.Proof.GaugeInsertionDeviation
public import CoreLean.WilsonLoop.Proof.RunCauchyRadius
import CoreLean.WilsonLoop.Core.ComponentSupport
import CoreLean.WilsonLoop.Proof.GaugePairSpacing

/-!
# The per-insertion bound at a critical background of the top order

## Main statements

* `InsertionGroup.norm_ofCurrent_le_of_critical` bounds a covariant insertion vanishing at the
  trivial pair by the deviation at any traversal of an embedded group. The insertion may read
  any subset of the dependence set.
* `StepGroup.norm_ofCurrent_le_of_critical` gives the bound with coefficient
  `C_g / (c_an ᾱ)` on the dependence set of a new group on a term without large fields.

For a run, `InsertionGroup.norm_ofCurrent_le_of_axialBackground` gives the estimate at every
order `n ≥ 1` by expressing the axial background in the units of that order.

## Implementation notes

The comparison box is chosen before testing the local field size `x = H b E`. Its alignment
is the one for the minimiser, of fine width `L^m s`. The local maximum on the enlarged box
enters only in the proof. The conclusion uses the whole comparison region, with the factor
`s²` already in `insertionDeviation`.

The step must be the top order of the scales of the critical field. This gives both the unit
spacing there and, for a label without large fields, the whole torus as top domain. The
analytic assumptions concern a single flat-subtracted insertion on a common domain of pairs,
with any outer variables fixed throughout.

## References

* [WL] `eq:insertion-deviation`, `eq:space-of-step`, `lem:background-gauge`, `eq:cauchy-constants`,
  `prop:new-deviation`, `eq:new-per-insertion`, `eq:local-field-size`.
-/

public section

open Finset PiTensorProduct CoreLean.RetainedVariational
open scoped Matrix.Norms.L2Operator TensorProduct

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The per-insertion estimate at a critical background** ([WL] `eq:new-per-insertion`).
Let the comparison region of the traversal lie in the top domain of the sequence. Suppose
`Y` is covariant on a domain containing the background pair and `𝒮_k(1)|_X`, is holomorphic
on the latter, and vanishes at the trivial pair. A bound `B` there and at the background
pair gives the deviation estimate with Schwarz radius `R₀` and `H ≥ B₃`. The cap on `R₀` is
the smallness needed for the gauge in the case `H b E < R₀` (`eq:local-field-size`). -/
theorem InsertionGroup.norm_ofCurrent_le_of_critical {S : Scales} {e R m R₂ M s l : ℕ}
    [NeZero R] [NeZero l] {he : e ≤ S.mT} (D : DomainSeq S e he R) (W : Finset (Site S.size))
    (V : Data G S) (U : GField G S.size) {r a₀ a₁ B₃ : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) {g : CubeGrid S.size} {κ : Type*} [DecidableEq κ] [Finite κ]
    {γ : κ → List (Bond S.size)} {h : s * l = S.size} {ℓ : κ → Loop l} {Λ : ℝ} {a : ℕ}
    (A : InsertionGroup g γ) (p : κ × ℕ) (ρ : ℕ)
    {d : κ → ℕ} (π : ∀ i, UnitaryRep G (d i)) (H β cF t R₀ B : ℝ)
    (X : Finset (Site S.size)) (D₀ : Set (PairOn N X))
    (Y : PairOn N X → ⨂[ℂ] i : A.intervals, Matrix (Fin (d i.1.1)) (Fin (d i.1.1)) ℂ)
    (hK : RetainedSupportOrbitAtCutoffs hG S.L m R₂ a₀ a₁ B₃)
    (hc : a₀ ≤ regAvgSmallConst G r S.L) (ha₁ : a₁ ≤ a₀) (hB₃ : 0 ≤ B₃)
    (hL : 11 ≤ S.L) (hk : 1 ≤ S.k) (hm : 2 ≤ m) (hR₂ : 1 ≤ R₂) (hRM : S.L * R₂ * S.L ^ m ≤ M)
    (hW : D.HasCollar W) (hcrit : IsCritical hr D W hG a₀ V (SupportField.restrict W U))
    (hM : M = S.L ^ e) (hs : s = S.L ^ S.k) (hside : g.side = M * s)
    (hρ : 2 * (s + ρ) ≤ M * s) (hγ : IsStepLoops γ s l h ℓ Λ a)
    (hA : A.Embeds M (boxConstant * M) l) (hp : p ∈ A.traversals M)
    (hΩ : A.comparisonRegion M (boxConstant * M) p ⊆ D.Ω S.k)
    (hconn : Cubes.IsTouchConn A.domain) (hX : X ⊆ A.dependenceSet ρ)
    (hH : 0 < H) (hBH : B₃ ≤ H) (hR : 0 < R₀) (hRt : R₀ ≤ t) (hsmall : R₀ ≤ 1 / 512)
    (hcurv : 10 * R₀ ≤ cF * t) (hcap : R₀ ≤ H * a₁ * R₂ * (S.L ^ m : ℕ))
    (hUD : PairOn.ofCurrent (S.spacing 0) hG X U.toConfig ∈ D₀)
    (hD : stepNbhd G S β cF S.k t 1 X ⊆ D₀)
    (hhol : PairOn.HolomorphicOn G (stepNbhd G S β cF S.k t 1 X) Y)
    (hcov : IsCovariantInsertion ℂ γ (fun i ↦ (π i).toGL) A.intervals D₀ Y)
    (hzero : Y PairOn.trivial = 0) (hB : ∀ q ∈ stepNbhd G S β cF S.k t 1 X, ‖Y q‖ ≤ B)
    (hUB : ‖Y (PairOn.ofCurrent (S.spacing 0) hG X U.toConfig)‖ ≤ B) :
    ‖Y (PairOn.ofCurrent (S.spacing 0) hG X U.toConfig)‖ ≤
      H * (4 * (boxConstant : ℝ) + 3) * M / R₀ * B *
        A.insertionDeviation M (boxConstant * M) p U := by
  -- Choose the enlarged comparison box once for both sides of the Schwarz threshold.
  obtain ⟨Q, b, hQ, hb, hgauge⟩ := A.exists_gauge_data_of_mul_lt D W V U hr hG p ρ hK hc ha₁
    hB₃ hL hk hm hR₂ hRM hW hcrit hM hs hside hρ hγ hA hp hΩ
  let E := (s : ℝ) ^ 2 * maxPlaqDev U (plaquettesMeeting Q)
  refine A.norm_ofCurrent_le_mul_insertionDeviation hG p π U Q b H β cF t R₀ E B X D₀ Y
    hside hconn hp hQ hb rfl hH.le hR hRt hsmall hcurv hUD hD hhol hcov hzero hB hUB
    fun hlt ↦ ?_
  have hcap' : R₀ ≤ H * (a₁ * R₂ * (S.L ^ m : ℕ)) := by
    rwa [← mul_assoc, ← mul_assoc]
  obtain ⟨u, F, hF, hbonds, hgrad⟩ := hgauge H R₀ (H * b * E) hBH hH hcap' rfl hlt
  -- At the top scale ξ = S.spacing 0. Restrict all three estimates to X.
  refine ⟨u, PairOn.exists_scaled_gauge_data hG S S.k U X (A.dependenceSet ρ) u F
    (S.spacing 0) (H * b * E) hX (by simp [Scales.spacing]) (fun e _ ↦ hF e.1 e.2) hbonds ?_⟩
  exact fun y μ ν hy ↦ hgrad y (hy (mem_plaqCorners_self y μ ν)) (μ, ν)

/-- **The per-insertion bound for a new group at the top step** ([WL] `prop:new-deviation`,
`eq:new-per-insertion`). The field on `W⁺` is critical at the density's cutoff and regular at
the independently chosen cutoff `a₀` of `lem:background-gauge`. The insertion reads the full
`8M`-neighbourhood. The coefficient `(C_g / c_an) / min α₀ α₁` of `eq:new-tail` uses the
gauge bound `B₃` of that selection and `c_G ≥ 5` in `eq:cauchy-constants`.
For the axial background of a run at any positive order, use
`InsertionGroup.norm_ofCurrent_le_of_axialBackground`. -/
theorem StepGroup.norm_ofCurrent_le_of_critical {C : CubeSystem} {κ : Type*}
    [DecidableEq κ] [Fintype κ] {γ : κ → List (Bond C.size)} {k : ℕ} {hk : k + 1 ≤ C.k}
    {t : CoreTerm C G k} {d : κ → ℕ} {F : DressedLoopForm t γ (d := d)}
    {P : Finset (Finset (C.pi (k + 1) hk).Idx)} {Λ : ℝ} {π : ∀ i, UnitaryRep G (d i)}
    {c : DressedLoopConstants Λ} {bd : DressedLoopBounds} {a : ℂ}
    {l : ℕ} [NeZero l] {h : C.L ^ (k + 1) * l = C.size} {ℓ : κ → Loop l} {q : ℕ}
    (c₀ : DensityConstants C G) (Z : Label C (k + 1)) (V : Data G C.toScales)
    (U : GField G C.size) (hF : F.IsDressed π c bd a c₀.hG) (hP : ∀ X ∈ P, Cubes.IsConn X)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) l h ℓ Λ q) (A : StepGroup hk F P) (p : κ × ℕ)
    (ch β cf cF cG α₀ α₁ B : ℝ) {m R₂ : ℕ} {a₀ a₁ B₃ : ℝ}
    (D : Set (PairOn N (A.toInsertionGroup.dependenceSet (8 * C.M))))
    (Y : PairOn N (A.toInsertionGroup.dependenceSet (8 * C.M)) →
      ⨂[ℂ] i : A.toInsertionGroup.intervals, Matrix (Fin (d i.1.1)) (Fin (d i.1.1)) ℂ)
    (hK : RetainedSupportOrbitAtCutoffs c₀.hG C.L m R₂ a₀ a₁ B₃)
    (ha₀ : a₀ ≤ regAvgSmallConst G c₀.r C.L) (ha₁ : a₁ ≤ a₀) (hB₃ : 0 < B₃) (hm : 2 ≤ m)
    (hR₂ : 1 ≤ R₂) (hRM : C.L * R₂ * C.L ^ m ≤ C.M)
    (hreg : SupportField.restrict Z.supportPlus U ∈
      regularFields Z.toDomainSeq Z.supportPlus c₀.hG a₀)
    (hL : 11 ≤ C.L) (htop : k + 1 = C.k) (hZ : Z.NoLargeFields)
    (hcrit : IsCritical c₀.hr Z.toDomainSeq Z.supportPlus c₀.hG c₀.a₀v V
      (SupportField.restrict Z.supportPlus U))
    (hρ : 2 * (C.L ^ (k + 1) + 8 * C.M) ≤ C.M * C.L ^ (k + 1))
    (hA : A.toInsertionGroup.Embeds C.M (boxConstant * C.M) l)
    (hp : p ∈ A.toInsertionGroup.traversals C.M)
    (hch : 1 ≤ ch) (hcf : 0 < cf) (hcF : 0 < cF) (hcG : 5 ≤ cG) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hsmall : cf / 2 * min (3 / 4) (cF / (2 * cG)) * min α₀ α₁ ≤ 1 / 512)
    (hcap : cf / 2 * min (3 / 4) (cF / (2 * cG)) * min α₀ α₁ ≤
      ch * B₃ * a₁ * R₂ * (C.L ^ m : ℕ))
    (hUD : PairOn.ofCurrent (C.spacing 0) c₀.hG _ U.toConfig ∈ D)
    (hD : stepNbhd G C.toScales β cF (k + 1) (stepRadius cf α₀ α₁) 1 _ ⊆ D)
    (hhol : PairOn.HolomorphicOn G
      (stepNbhd G C.toScales β cF (k + 1) (stepRadius cf α₀ α₁) 1 _) Y)
    (hcov : IsCovariantInsertion ℂ γ (fun i ↦ (π i).toGL) A.toInsertionGroup.intervals D Y)
    (hzero : Y PairOn.trivial = 0)
    (hB : ∀ z ∈ stepNbhd G C.toScales β cF (k + 1) (stepRadius cf α₀ α₁) 1 _, ‖Y z‖ ≤ B)
    (hUB : ‖Y (PairOn.ofCurrent (C.spacing 0) c₀.hG _ U.toConfig)‖ ≤ B) :
    ‖Y (PairOn.ofCurrent (C.spacing 0) c₀.hG _ U.toConfig)‖ ≤
      ch * B₃ * (4 * (boxConstant : ℝ) + 3) * C.M /
          (cf / 2 * min (3 / 4) (cF / (2 * cG))) / min α₀ α₁ * B *
        A.toInsertionGroup.insertionDeviation C.M (boxConstant * C.M) p U := by
  have hBH := le_mul_of_one_le_left hB₃.le hch
  have hΩ : Z.toDomainSeq.Ω C.k = univ := hZ.Ω_eq_univ htop.ge
  have ht := stepRadius_pos hcf hα₀ hα₁
  have hradius := cauchyFactor_mul_stepRadius cf cF cG α₀ α₁
  have hstep := congrArg (fun j ↦ stepNbhd G C.toScales β cF j (stepRadius cf α₀ α₁) 1
    (A.toInsertionGroup.dependenceSet (8 * C.M))) htop
  rw [hstep] at hD hhol hB
  rw [div_div]
  refine A.toInsertionGroup.norm_ofCurrent_le_of_critical Z.toDomainSeq Z.supportPlus V U
    c₀.hr c₀.hG p (8 * C.M) π (ch * B₃) β cF (stepRadius cf α₀ α₁) _ B _ D Y hK
    ha₀ ha₁ hB₃.le hL (by omega) hm hR₂ hRM Z.hasCollar_supportPlus
    (hcrit.of_mem_regularFields hreg) rfl
    (congrArg (C.L ^ ·) htop) (C.pi_side hk) hρ hγ hA hp ?_ (A.isTouchConn_domain hF hP hγ)
    (Subset.refl _) (hB₃.trans_le hBH) hBH
    (hradius ▸ cauchyRadius_pos hcF (by linarith) ht) (hradius ▸ cauchyRadius_le ht.le)
    hsmall (hradius ▸ ten_mul_cauchyRadius_le hcF hcG ht) hcap hUD hD hhol hcov hzero hB hUB
  rw [hΩ]
  exact subset_univ _

end CoreLean.WilsonLoop
