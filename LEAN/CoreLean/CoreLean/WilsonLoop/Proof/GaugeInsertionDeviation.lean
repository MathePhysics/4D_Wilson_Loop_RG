module

public import CoreLean.WilsonLoop.Proof.CovariantInsertionDisc
public import CoreLean.WilsonLoop.Proof.NewInsertionDeviation
public import CoreLean.WilsonLoop.Proof.StepGroup
public import CoreLean.WilsonLoop.Proof.StepGroupCovering
import CoreLean.WilsonLoop.GaugeGroup.ExpAnalytic
import CoreLean.WilsonLoop.Proof.InsertionDisc
import CoreLean.WilsonLoop.Proof.RunCauchyRadius

/-!
# The deviation bound from a local gauge — [WL] `prop:new-deviation`, `eq:new-per-insertion`

[WL] `prop:new-deviation` bounds an insertion which vanishes at the trivial pair, at the pair of a
gauge field with its current, by the deviation of the field near the group.  This file deduces the
bound from local gauge data as in [WL] `lem:background-gauge`: a gauge in which the field is
`e^{iξA}` on the dependence set, with `A`, its differences and the current at most the local size
`x = H b E` (`eq:local-field-size`).  The gauge is needed only for `x < R`, the Cauchy radius.

## Main statements

* `IsStepNbhdRep.memComplexified`: the pairs of `𝒮_n(U)` are complex pairs when `U` is
  `G^c`-valued.
* `InsertionGroup.norm_ofCurrent_le_mul_insertionDeviation`: **[WL] `eq:new-per-insertion`** for a
  covariant insertion vanishing at the trivial pair, from the local gauge data.
* `StepGroup.norm_ofCurrent_le_mul_insertionDeviation`: the same for a group made at the step
  `k + 1`, with the constants of `eq:cauchy-constants`.

## Implementation notes

* **Units.**  The form is measured in the units of the scale `n`: `a_n ‖A‖`, `a_n² ‖D A‖` and
  `a_n³ ‖J‖`.  At `a_n = 1` these are the bounds of `eq:background-gauge`.
* **The domains.**  The insertion is covariant on `D` (the space of the step), which contains the
  pair of the field and the neighbourhood `𝒮_n(1)`.  Holomorphy and the bound `B` are used only on
  `𝒮_n(1)`, and the bound also at the pair of the field itself, which need not lie in `𝒮_n(1)`.
* **The gauge data** are a hypothesis on the case `x < R` alone.  The set `Q` (the enlarged box
  `𝒬⁺`) and the side `b` of `𝒬` are chosen before the cases are separated.

## References

* [WL] `eq:insertion-deviation`, `lem:background-gauge`, `eq:background-gauge`,
  `eq:cauchy-constants`, `prop:new-deviation`, `eq:new-per-insertion`, `eq:local-field-size`,
  `eq:space-of-step`, `lem:group-covering`(iv).
-/

public section

open Finset PiTensorProduct
open scoped Matrix.Norms.L2Operator TensorProduct

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-- **The pairs of `𝒮_n(U)` are complex pairs** when `U` has its values in `G^c` on the bonds of
`X` ([WL] `eq:space-of-step`: `𝐔 = e^{i a₀ A'} U` with `A'` and `𝐉` in `𝔤^c`). -/
theorem IsStepNbhdRep.memComplexified {S : Scales} {β cF a : ℝ} {n : ℕ} {X : Finset (Site S.size)}
    {U : Config N S.size} {q : PairOn N X} {A : Form1 N S.size}
    (h : IsStepNbhdRep G S β cF n a U q A) (hG : G.LieInput)
    (hU : ∀ e ∈ bondsIn X, U e.1 e.2 ∈ G.complexified) : q.MemComplexified G := fun e ↦ by
  refine ⟨?_, h.J_mem e⟩
  rw [h.eq, mul_smul]
  exact G.complexified.mul_mem (GaugeGroup.expU_I_smul_mem_complexified
    ((G.lieCSubmodule hG).smul_mem _ (h.form_mem _ e.2))) (hU _ e.2)

variable [NeZero N]

/-- **The deviation bound of an insertion from local gauge data** ([WL] `prop:new-deviation`,
`eq:new-per-insertion`).  Let `W` be a group with a connected domain on the grid of side `M s`, `p`
a traversal of its step, `Q` a set of sites of the comparison region (the enlarged box `𝒬⁺`),
`b ≤ 2 R_t + 1 + 2M` (the side of `𝒬`), and `E = s² max_p |U(∂p) - 1|` over the plaquettes meeting
`Q`.  Let `Y` be an insertion which is covariant on `D`, vanishes at the trivial pair, and is
holomorphic and at most `B` on `𝒮_n(1)|_X ⊆ D`; and let the pair of `U` with its current lie in
`D`, with `‖Y‖ ≤ B` there.  If, in the case `H b E < R`, some gauge transform of this pair is
`(e^{i a₀ A}, J)` on `X`, with `A`, its differences and `J` at most `H b E` in the units of the
scale `n` (`eq:background-gauge`), then `‖Y‖ ≤ H (4 C_box + 3) M / R · B · Dev_𝔫(W; U)` at the pair
of `U`.  Here `H` stands for `c_h B₃` and `R` for `c_an ᾱ` (`eq:cauchy-constants`). -/
theorem InsertionGroup.norm_ofCurrent_le_mul_insertionDeviation {M s : ℕ} (hG : G.LieInput)
    {S : Scales} {n : ℕ} {g : CubeGrid S.size} {κ : Type*} [DecidableEq κ]
    {γ : κ → List (Bond S.size)} {d : κ → ℕ} (W : InsertionGroup g γ) (p : κ × ℕ)
    (π : ∀ i, UnitaryRep G (d i)) (U : GField G S.size) (Q : Finset (Site S.size)) (b : ℕ)
    (H β cF a R E B : ℝ) (X : Finset (Site S.size)) (D : Set (PairOn N X))
    (Y : PairOn N X → ⨂[ℂ] i : W.intervals, Matrix (Fin (d i.1.1)) (Fin (d i.1.1)) ℂ)
    (hg : g.side = M * s) (hW : Cubes.IsTouchConn W.domain) (hp : p ∈ W.traversals M)
    (hQ : Q ⊆ W.comparisonRegion M (boxConstant * M) p)
    (hb : b ≤ 2 * (boxConstant * M * (W.reachIndex M (boxConstant * M) p + 1)) + 1 + 2 * M)
    (hE : E = (s : ℝ) ^ 2 * maxPlaqDev U (plaquettesMeeting Q))
    (hH : 0 ≤ H) (hR : 0 < R) (hRa : R ≤ a) (hsmall : R ≤ 1 / 512) (hcurv : 10 * R ≤ cF * a)
    (hUD : PairOn.ofCurrent (S.spacing 0) hG X U.toConfig ∈ D)
    (hD : stepNbhd G S β cF n a 1 X ⊆ D)
    (hhol : PairOn.HolomorphicOn G (stepNbhd G S β cF n a 1 X) Y)
    (hcov : IsCovariantInsertion ℂ γ (fun i ↦ (π i).toGL) W.intervals D Y)
    (hzero : Y PairOn.trivial = 0) (hB : ∀ q ∈ stepNbhd G S β cF n a 1 X, ‖Y q‖ ≤ B)
    (hUB : ‖Y (PairOn.ofCurrent (S.spacing 0) hG X U.toConfig)‖ ≤ B)
    (hgauge : H * b * E < R →
      ∃ (w : GaugeTransform G.carrier S.size) (A J : Form1 N S.size),
        PairOn.ofConfig X (expMul (S.spacing 0) A 1) J =
          GaugeTransform.map G.carrier.subtype w •
            PairOn.ofCurrent (S.spacing 0) hG X U.toConfig ∧
        (∀ e ∈ bondsIn X, A e.1 e.2 ∈ G.lieC ∧ S.spacing n * ‖A e.1 e.2‖ ≤ H * b * E) ∧
        (∀ y μ ν, plaqCorners y μ ν ⊆ X →
          S.spacing n ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 μ (A ν) y‖ ≤ H * b * E) ∧
        ∀ e ∈ bondsIn X, J e.1 e.2 ∈ G.lieC ∧ S.spacing n ^ 3 * ‖J e.1 e.2‖ ≤ H * b * E) :
    ‖Y (PairOn.ofCurrent (S.spacing 0) hG X U.toConfig)‖ ≤
      H * (4 * (boxConstant : ℝ) + 3) * M / R * B *
        W.insertionDeviation M (boxConstant * M) p U := by
  subst hE
  refine norm_le_mul_insertionDeviation W p U Q b H R B _ hg hW hp hQ hb hH hR hUB fun hlt ↦ ?_
  have hx : 0 ≤ H * b * ((s : ℝ) ^ 2 * maxPlaqDev U (plaquettesMeeting Q)) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (maxPlaqDev_nonneg _ _))
  obtain ⟨w, A, J, hw, hA, hgrad, hJ⟩ := hgauge hlt
  refine hcov.exists_disc_of_expMul W.intervals π Y D (stepNbhd G S β cF n a 1 X) A J
    (S.spacing 0) _ _ R B hx hlt hUD hD hhol hzero hB (fun z hz ↦ ?_) ⟨w, hw⟩
  have hmem := mem_stepNbhd_expMul_smul_one G S X n β cF a R _ A J hG hx hR hRa hsmall hcurv
    hA hgrad hJ z hz
  exact ⟨hmem, hmem.choose_spec.memComplexified hG fun _ _ ↦ G.complexified.one_mem⟩

/-- **The deviation bound of a group made at the step `k + 1`** ([WL] `prop:new-deviation`,
`eq:new-per-insertion`): `InsertionGroup.norm_ofCurrent_le_mul_insertionDeviation` on the
dependence set of the group, in the units of the scale `k + 1`, with the radius `𝖺 = stepRadius`
of the step (`eq:step-radius`), `H = c_h B₃` and `R = c_an min(α₀, α₁)`.  The coefficient is
`C_g / c_an / min(α₀, α₁)` with `C_g = c_h B₃ (4 C_box + 3) M` and
`c_an = ½ c_𝖿 min(3/4, c_F/(2 c_G))` (`eq:cauchy-constants`), as `eq:new-tail` takes it
(`StepGroup.tsum_newDeviationCoeff_le`, with `K = C_g / c_an`).  The connectedness of the domain
is `lem:group-covering`(iv). For a critical background at the top order,
`StepGroup.norm_ofCurrent_le_of_critical` supplies the comparison box and gauge from
`lem:background-gauge`. -/
theorem StepGroup.norm_ofCurrent_le_mul_insertionDeviation {C : CubeSystem} {κ : Type*}
    [DecidableEq κ] [Fintype κ] {γ : κ → List (Bond C.size)} {k : ℕ} {hk : k + 1 ≤ C.k}
    {t : CoreTerm C G k} {d : κ → ℕ} {F : DressedLoopForm t γ (d := d)}
    {P : Finset (Finset (C.pi (k + 1) hk).Idx)} {Λ : ℝ} {π : ∀ i, UnitaryRep G (d i)}
    {c : DressedLoopConstants Λ} {bd : DressedLoopBounds} {a₀ : ℂ} {hG : G.LieInput} {m : ℕ}
    [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {l : ℕ}
    (hF : F.IsDressed π c bd a₀ hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ l) (A : StepGroup hk F P) (p : κ × ℕ)
    (U : GField G C.size) (Q : Finset (Site C.size)) (b : ℕ)
    (ch B₃ β cf cF cG α₀ α₁ E B : ℝ)
    (D : Set (PairOn N (A.toInsertionGroup.dependenceSet (8 * C.M))))
    (Y : PairOn N (A.toInsertionGroup.dependenceSet (8 * C.M)) →
      ⨂[ℂ] i : A.toInsertionGroup.intervals, Matrix (Fin (d i.1.1)) (Fin (d i.1.1)) ℂ)
    (hp : p ∈ A.toInsertionGroup.traversals C.M)
    (hQ : Q ⊆ A.toInsertionGroup.comparisonRegion C.M (boxConstant * C.M) p)
    (hb : b ≤ 2 * (boxConstant * C.M *
      (A.toInsertionGroup.reachIndex C.M (boxConstant * C.M) p + 1)) + 1 + 2 * C.M)
    (hE : E = ((C.L ^ (k + 1) : ℕ) : ℝ) ^ 2 * maxPlaqDev U (plaquettesMeeting Q))
    (hH : 0 ≤ ch * B₃) (hcf : 0 < cf) (hcF : 0 < cF) (hcG : 5 ≤ cG) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hsmall : cf / 2 * min (3 / 4) (cF / (2 * cG)) * min α₀ α₁ ≤ 1 / 512)
    (hUD : PairOn.ofCurrent (C.spacing 0) hG _ U.toConfig ∈ D)
    (hD : stepNbhd G C.toScales β cF (k + 1) (stepRadius cf α₀ α₁) 1 _ ⊆ D)
    (hhol : PairOn.HolomorphicOn G
      (stepNbhd G C.toScales β cF (k + 1) (stepRadius cf α₀ α₁) 1 _) Y)
    (hcov : IsCovariantInsertion ℂ γ (fun i ↦ (π i).toGL) A.toInsertionGroup.intervals D Y)
    (hzero : Y PairOn.trivial = 0)
    (hB : ∀ q ∈ stepNbhd G C.toScales β cF (k + 1) (stepRadius cf α₀ α₁) 1 _, ‖Y q‖ ≤ B)
    (hUB : ‖Y (PairOn.ofCurrent (C.spacing 0) hG _ U.toConfig)‖ ≤ B)
    (hgauge : ch * B₃ * b * E < cf / 2 * min (3 / 4) (cF / (2 * cG)) * min α₀ α₁ →
      ∃ (w : GaugeTransform G.carrier C.size) (A' J : Form1 N C.size),
        PairOn.ofConfig (A.toInsertionGroup.dependenceSet (8 * C.M))
            (expMul (C.spacing 0) A' 1) J =
          GaugeTransform.map G.carrier.subtype w •
            PairOn.ofCurrent (C.spacing 0) hG _ U.toConfig ∧
        (∀ e ∈ bondsIn (A.toInsertionGroup.dependenceSet (8 * C.M)),
          A' e.1 e.2 ∈ G.lieC ∧ C.spacing (k + 1) * ‖A' e.1 e.2‖ ≤ ch * B₃ * b * E) ∧
        (∀ y μ ν, plaqCorners y μ ν ⊆ A.toInsertionGroup.dependenceSet (8 * C.M) →
          C.spacing (k + 1) ^ 2 * ‖Dfw (C.spacing 0 : ℂ) 1 μ (A' ν) y‖ ≤ ch * B₃ * b * E) ∧
        ∀ e ∈ bondsIn (A.toInsertionGroup.dependenceSet (8 * C.M)),
          J e.1 e.2 ∈ G.lieC ∧ C.spacing (k + 1) ^ 3 * ‖J e.1 e.2‖ ≤ ch * B₃ * b * E) :
    ‖Y (PairOn.ofCurrent (C.spacing 0) hG _ U.toConfig)‖ ≤
      ch * B₃ * (4 * (boxConstant : ℝ) + 3) * C.M / (cf / 2 * min (3 / 4) (cF / (2 * cG))) /
          min α₀ α₁ * B *
        A.toInsertionGroup.insertionDeviation C.M (boxConstant * C.M) p U := by
  have ha : 0 < stepRadius cf α₀ α₁ := stepRadius_pos hcf hα₀ hα₁
  have hradius := cauchyFactor_mul_stepRadius cf cF cG α₀ α₁
  rw [div_div]
  exact A.toInsertionGroup.norm_ofCurrent_le_mul_insertionDeviation hG p π U Q b (ch * B₃) β cF
    (stepRadius cf α₀ α₁) _ E B _ D Y (C.pi_side hk) (A.isTouchConn_domain hF hP hγ) hp hQ hb hE
    hH (hradius ▸ cauchyRadius_pos hcF (by linarith) ha) (hradius ▸ cauchyRadius_le ha.le) hsmall
    (hradius ▸ ten_mul_cauchyRadius_le hcF hcG ha) hUD hD hhol hcov hzero hB hUB hgauge

end CoreLean.WilsonLoop
