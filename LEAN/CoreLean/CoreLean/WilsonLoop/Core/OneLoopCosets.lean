module

public import CoreLean.WilsonLoop.Core.ExactDecompositionProof
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlock

/-!
# The functionals of the levels on the Bloch cosets, and the terms of the current

Supplement `S-sec:symbols`, "Cosets": the hypotheses `S-eq:linear-setting` of the exact
decomposition fail on a whole torus near the trivial configuration (`D_U` has the constant
`0`-forms in its kernel at `U = 1`, and `log det(D_Uᵀ D_U)` is unbounded nearby).  The Supplement
therefore works on one Bloch coset `𝒪 = p' + ℤp` of the momentum `p` at a time: every operator of a
level commutes with the translations `T_p` which fix the plane wave of `p`, hence is block-diagonal
in the real Bloch blocks `X_𝒪` of the pairs `{𝒪, -𝒪}`, and on a block `𝒪 ≠ ℤp` the hypotheses
hold, so that `S-prop:exact-decomposition`, `S-cor:one-step` and `S-lem:full-space-form` hold
there.  Step 1 of the proof of `S-prop:one-loop-window` sums the functionals `F_j` of the levels
over the blocks `𝒪 ≠ ℤp` and defines the terms of the current `𝒥^{(j)}` (`S-eq:current-term`) on
each of them.

This file defines these objects for any data of the levels which commute with `T_p`, in the
setting of `S-cor:one-step` (`sum_log_oneLoopFactor`): the levels `Z_j`, `Ȳ_j` carry
representations of the translations of the coarse torus, and the maps `D̄_j`, `Q̃_j`, `P̃_j` commute
with `T_p = ker ψ₀`.  The operators of the construction on the tori of the chain (`D_U`,
`h = (1 - Π_D) 𝐇 (1 - Π_D)`, `Q_j(U)`, `D̄_j`) are instances to be supplied.

## Main definitions

* `CoreLean.WilsonLoop.blochLevelFunctional ρZ ρY ψ₀ h D̄ Q̃ j O`: **the functional `F_j` of the
  level `j` on the block `O = {𝒪, -𝒪}`** (`S-eq:level-functional` for the blocks of `h`, `Q_j`,
  `D̄_j`).
* `CoreLean.WilsonLoop.sumBlochLevelFunctional ρZ ρY ψ₀ h D̄ Q̃ j`: `F_j` summed over the blocks
  `𝒪 ≠ ℤp` (`AddChar.nonzeroBlochPairs`), the functional whose polarisation along the
  configuration of Step 1 will be the coset sum `Π^{(m)}_{F_j}` of `S-eq:window-identity`.
* `CoreLean.WilsonLoop.blochCurrentTerm ρZ ρY ψ₀ h D̄ Q̃ logZ j O`: **the term of the current**
  `𝒥^{(j)} = log Z^{(j)} - (F_{j+1} - F_j)` on the block `O` (`S-eq:current-term`), for given
  logarithms `logZ j O` of the normalisations of the steps on the blocks.

## Main statements

* `CoreLean.WilsonLoop.isLinearGaugeSetting_blochBlockMap`: **the hypotheses
  `S-eq:linear-setting` on a block** (Supplement `S-sec:symbols`, "Cosets"): the conditions which
  survive the restriction (symmetry of `h`, `h D = 0`, `Q` onto, `P Pᵀ = 1`, `Q D = D̄ P`) hold on
  every block when they hold on the whole space, and the others are asked on the block; the
  positivity of `h` on the block follows.
* `CoreLean.WilsonLoop.isLinearGaugeSetting_levelForm_blochBlockMap`: the setting of the step
  `j` (`S-cor:one-step`) on a block, from the settings of the levels `j` and `j + 1` there.
* `CoreLean.WilsonLoop.sum_sum_log_eq_sumBlochLevelFunctional_add`: **the telescoping in Step 1 of
  `S-prop:one-loop-window`**, the part of `S-eq:window-identity` which follows from
  `S-eq:current-term`: `Σ_{j<k} Σ_{𝒪 ≠ ℤp} log Z^{(j)}_𝒪 = F_k - F_0 + 𝒥_k`, with
  `𝒥_k = Σ_{j<k} Σ_{𝒪 ≠ ℤp} 𝒥^{(j)}_𝒪`.
* `CoreLean.WilsonLoop.blochCurrentTerm_eq_sub_log_oneLoopFactor`: on a block on which the levels
  `j` and `j + 1` satisfy the hypotheses, `𝒥^{(j)}_𝒪 = log Z^{(j)}_𝒪 - log Z^{(j)}[h]_𝒪`: the term
  of the current is the difference between the normalisation of the step and the one-loop factor of
  the step for the gauge invariant form `h` (`S-eq:current-term` with `S-cor:one-step`).

## Implementation notes

* **Blocks.**  The blocks are the ranges of the real Bloch projections
  (`Representation.blochBlock`), indexed by `Finset (Ĝ ⧸ ℤψ₀)`; only the pairs `{𝒪, -𝒪}` are
  nonzero (`Representation.realBlochProj_eq_zero`).  The maps are restricted to the blocks by
  compression (`Representation.blochBlockMap`), which is the restriction for the maps which commute
  with `T_p` and makes the definitions total.
* **The normalisations.**  The normalisation `Z^{(j)}` of the paper is a constrained Gaussian
  integral over the fields of the step `j + 1`, whose spaces are not those of the levels; its
  restriction to the blocks is an input here (`logZ`).  For a normalisation which is a
  determinant of an operator commuting with `T_p`, the logarithm is the sum of its restrictions to
  the cosets (`Representation.IsKerIntertwining.log_det_eq_add_sum_nonzeroBlochPairs`).
* **Not here.**  The restriction of `log Z^{(j)}` to the cosets, the identity
  `log Z^{(j)} = log Z^{(j)}_{ℤp} + Σ_{𝒪 ≠ ℤp} log Z^{(j)}_𝒪` at a configuration invariant under
  `T_p`, and this telescoping instantiated with it are in `Core/BlochNormalisation.lean`
  (`ZeroCouplingSetting.sum_log_levelNormalisation_eq_add`).  The rest of `S-eq:window-identity`
  (`𝓛_k = Σ_j log Z^{(j)} + const` from `S-prop:gaussian-total`, and the term of `ℤp`) waits on
  the data of the levels of the construction and on the configuration `U(τ) = e^{i a_0 𝓗_k(τB)}`
  invariant under `T_p` along which Step 1 differentiates, as do the statements of Steps 1–3 of
  `S-prop:one-loop-window` about them.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-sec:exact-decomposition` (`S-eq:linear-setting`,
  `S-def:level-functionals`, `S-cor:one-step`), `S-sec:current-terms` (`S-eq:current-term`),
  `S-prop:one-loop-window` (Step 1, `S-eq:window-identity`).
-/

@[expose] public section

open Finset LinearMap Module Representation
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

variable {G : Type*} [AddCommGroup G] [Fintype G] {ψ₀ : AddChar G ℂ}

/-- **The composite of a sequence of intertwining maps is intertwining**: if each
`f i : E i → E (i + 1)`, `i < j`, intertwines `ρ i` and `ρ (i + 1)`, then `seqComp f j` intertwines
`ρ 0` and `ρ j`.  For the restrictions to `T_p = ker ψ₀`: the `j`-fold average
`Q_j = Q̃_{j-1} ⋯ Q̃_0` of maps which commute with `T_p` commutes with `T_p`. -/
theorem isIntertwiningMap_seqComp {M : Type*} [Monoid M] {E : ℕ → Type*}
    [∀ j, AddCommGroup (E j)] [∀ j, Module ℝ (E j)] {ρ : ∀ j, Representation ℝ M (E j)}
    {f : ∀ j, E j →ₗ[ℝ] E (j + 1)} :
    ∀ {j}, (∀ i < j, (ρ i).IsIntertwiningMap (ρ (i + 1)) (f i)) →
      (ρ 0).IsIntertwiningMap (ρ j) (seqComp f j)
  | 0, _ => isIntertwiningMap_id _
  | j + 1, hf => (hf j j.lt_succ_self).comp
      (isIntertwiningMap_seqComp fun i hi ↦ hf i (hi.trans j.lt_succ_self))

/-! ### The hypotheses of the setting on a block -/

section Setting

variable {X Y Z Ybar : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Ybar] [InnerProductSpace ℝ Ybar] [FiniteDimensional ℝ Ybar]
  {ρX : Representation ℝ (Multiplicative G) X} {ρY : Representation ℝ (Multiplicative G) Y}
  {ρZ : Representation ℝ (Multiplicative G) Z} {ρYbar : Representation ℝ (Multiplicative G) Ybar}
  {D : Y →ₗ[ℝ] X} {h : X →ₗ[ℝ] X} {Q : X →ₗ[ℝ] Z} {P : Y →ₗ[ℝ] Ybar} {Dbar : Ybar →ₗ[ℝ] Z}

/-- **The hypotheses `S-eq:linear-setting` on a Bloch block** (Supplement `S-sec:symbols`,
"Cosets": "the hypotheses (`S-eq:linear-setting`) hold on `𝒪` …, and
`S-prop:exact-decomposition`, `S-cor:one-step`, and `S-lem:full-space-form` hold there").  Let the
maps `D`, `Q`, `P`, `D̄` commute with the translations `T_p = ker ψ₀`, and let the representations
`ρY`, `ρȲ` on the gauge parameters be orthogonal (`ρX` and `ρZ` are arbitrary, and `h` need not
commute with `T_p`).  If on the whole spaces `h` is symmetric with `h D = 0`, `Q` is onto,
`P Pᵀ = 1` and `Q D = D̄ P`, and on the block `O` the maps `D` and `D̄` are injective and `h` is
positive definite on the fields of the block orthogonal to `D(Y_O)`, then the blocks of the maps
on `O` satisfy the hypotheses.  The positivity of the block of `h` follows from `h D = 0` and the
definiteness (`LinearMap.IsSymmetric.isPositive_of_le_ker`).  The injectivity and the
definiteness fail on the whole torus at `U = 1` (on the block `ℤp`, which contains the
constants), which is why they are asked on the block only. -/
theorem isLinearGaugeSetting_blochBlockMap (hρY : ρY.IsUnitary) (hρYbar : ρYbar.IsUnitary)
    (hD : ρY.IsKerIntertwining ρX ψ₀ D) (hQ : ρX.IsKerIntertwining ρZ ψ₀ Q)
    (hP : ρY.IsKerIntertwining ρYbar ψ₀ P)
    (hDbar : ρYbar.IsKerIntertwining ρZ ψ₀ Dbar) (hsymm : h.IsSymmetric) (hhD : h ∘ₗ D = 0)
    (hQsurj : Function.Surjective Q) (hPP : P ∘ₗ P.adjoint = LinearMap.id)
    (hQD : Q ∘ₗ D = Dbar ∘ₗ P) {O : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (hDinj : Set.InjOn D (ρY.blochBlock ψ₀ O)) (hDbarinj : Set.InjOn Dbar (ρYbar.blochBlock ψ₀ O))
    (hdef : ∀ x ∈ ρX.blochBlock ψ₀ O, (∀ y ∈ ρY.blochBlock ψ₀ O, ⟪D y, x⟫ = 0) → x ≠ 0 →
      0 < ⟪x, h x⟫) :
    IsLinearGaugeSetting (blochBlockMap ρY ρX ψ₀ D O) (blochBlockMap ρX ρX ψ₀ h O)
      (blochBlockMap ρX ρZ ψ₀ Q O) (blochBlockMap ρY ρYbar ψ₀ P O)
      (blochBlockMap ρYbar ρZ ψ₀ Dbar O) := by
  have hhD' : blochBlockMap ρX ρX ψ₀ h O ∘ₗ blochBlockMap ρY ρX ψ₀ D O = 0 := by
    rw [← hD.blochBlockMap_comp, hhD, blochBlockMap_zero]
  have hdef' : ∀ x ∈ (range (blochBlockMap ρY ρX ψ₀ D O))ᗮ, x ≠ 0 →
      0 < ⟪x, blochBlockMap ρX ρX ψ₀ h O x⟫ := fun x hx hx0 ↦ by
    rw [blochBlockMap_self, LinearMap.inner_compress]
    refine hdef x x.2 (fun y hy ↦ ?_) fun h0 ↦ hx0 (Subtype.ext h0)
    have := Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ ⟨y, hy⟩) hx
    rwa [Submodule.coe_inner, hD.coe_blochBlockMap_apply] at this
  refine
    { injective_D := hD.injective_blochBlockMap hDinj
      injective_Dbar := hDbar.injective_blochBlockMap hDbarinj
      isPositive_h := ?_
      h_comp_D := hhD'
      inner_pos := hdef'
      surjective_Q := hQ.surjective_blochBlockMap hQsurj O
      P_comp_adjoint := by
        rw [adjoint_blochBlockMap, ← (hP.adjoint hρY hρYbar).blochBlockMap_comp, hPP,
          blochBlockMap_id]
      Q_comp_D := by rw [← hD.blochBlockMap_comp, hQD, hP.blochBlockMap_comp] }
  refine (hsymm.compress _).isPositive_of_le_ker (K := range (blochBlockMap ρY ρX ψ₀ D O))
    (fun _ ⟨y, hy⟩ ↦ hy ▸ LinearMap.congr_fun hhD' y) fun x hx ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · exact (hdef' x hx hx0).le

end Setting

/-! ### The functionals of the levels on the blocks, and the terms of the current -/

section Levels

variable {Zs Ys : ℕ → Type*}
  [∀ j, NormedAddCommGroup (Zs j)] [∀ j, InnerProductSpace ℝ (Zs j)]
  [∀ j, FiniteDimensional ℝ (Zs j)]
  [∀ j, NormedAddCommGroup (Ys j)] [∀ j, InnerProductSpace ℝ (Ys j)]
  [∀ j, FiniteDimensional ℝ (Ys j)]
  (ρZ : ∀ j, Representation ℝ (Multiplicative G) (Zs j))
  (ρY : ∀ j, Representation ℝ (Multiplicative G) (Ys j)) (ψ₀ : AddChar G ℂ)
  (h : Zs 0 →ₗ[ℝ] Zs 0) (Dbar : ∀ j, Ys j →ₗ[ℝ] Zs j) (Qs : ∀ j, Zs j →ₗ[ℝ] Zs (j + 1))

/-- **The functional `F_j` of the level `j` on the Bloch block `O`** (Supplement
`S-def:level-functionals`, `S-eq:level-functional`, on the fields of a coset as in
`S-sec:symbols`, "Cosets"): `F_{j,O} = ½ log det_⊥ Δ_{j,O} - ½ log det(D̄_{j,O}ᵀ D̄_{j,O})`, the
functional of the level of the blocks on `O` of the form `h`, of the `j`-fold average
`Q_j = Q̃_{j-1} ⋯ Q̃_0` (`seqComp`) and of the coarse gauge action `D̄_j` (`D̄_0 = D`). -/
def blochLevelFunctional (j : ℕ) (O : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀)) : ℝ :=
  levelFunctional (blochBlockMap (ρZ 0) (ρZ 0) ψ₀ h O)
    (blochBlockMap (ρZ 0) (ρZ j) ψ₀ (seqComp Qs j) O) (blochBlockMap (ρY j) (ρZ j) ψ₀ (Dbar j) O)

/-- **The functional `F_j` on the cosets `𝒪 ≠ ℤp`**: the sum of `F_{j,𝒪}` over the pairs
`{𝒪, -𝒪}` with `𝒪 ≠ ℤp` (Supplement `S-prop:one-loop-window`, Step 1: "on a coset `𝒪 ≠ ℤp₀`,
where the functionals `F_j` are defined").  Its coefficient of the second order along the
configuration of Step 1 will be the coset sum `Π^{(m)}_{F_j}` of `S-eq:window-identity`, once
that configuration is defined. -/
def sumBlochLevelFunctional (j : ℕ) : ℝ :=
  ∑ O ∈ ψ₀.nonzeroBlochPairs, blochLevelFunctional ρZ ρY ψ₀ h Dbar Qs j O

/-- **The term of the current on a Bloch block** (Supplement `S-eq:current-term`, on the block
`O` as in Step 1 of `S-prop:one-loop-window`): `𝒥^{(j)}_O = log Z^{(j)}_O - (F_{j+1,O} - F_{j,O})`,
for the logarithms `logZ j O` of the normalisations of the steps `j + 1` on the blocks. -/
def blochCurrentTerm (logZ : ℕ → Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀) → ℝ) (j : ℕ)
    (O : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀)) : ℝ :=
  logZ j O - (blochLevelFunctional ρZ ρY ψ₀ h Dbar Qs (j + 1) O -
    blochLevelFunctional ρZ ρY ψ₀ h Dbar Qs j O)

/-- **The telescoping in Step 1 of `S-prop:one-loop-window`**: the part of
`S-eq:window-identity` which follows from `S-eq:current-term`.  On the cosets `𝒪 ≠ ℤp` the sum of
the logarithms of the normalisations of the first `k` steps is `F_k - F_0 + 𝒥_k`,
`Σ_{j<k} Σ_{𝒪 ≠ ℤp} log Z^{(j)}_𝒪 = F_k - F_0 + Σ_{j<k} Σ_{𝒪 ≠ ℤp} 𝒥^{(j)}_𝒪`, by the definition
of the terms of the current, for any `logZ`.  With `logZ` the restriction of `log Z^{(j)}` to the
cosets it is `ZeroCouplingSetting.sum_log_levelNormalisation_eq_add`
(`Core/BlochNormalisation.lean`).
The rest of `S-eq:window-identity` (the gaussian total `𝓛_k`, the term of `ℤp`, and the
coefficients of the second order) waits on the data of the levels of the chain. -/
theorem sum_sum_log_eq_sumBlochLevelFunctional_add
    (logZ : ℕ → Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀) → ℝ) (k : ℕ) :
    ∑ j ∈ range k, ∑ O ∈ ψ₀.nonzeroBlochPairs, logZ j O =
      sumBlochLevelFunctional ρZ ρY ψ₀ h Dbar Qs k - sumBlochLevelFunctional ρZ ρY ψ₀ h Dbar Qs 0 +
        ∑ j ∈ range k, ∑ O ∈ ψ₀.nonzeroBlochPairs,
          blochCurrentTerm ρZ ρY ψ₀ h Dbar Qs logZ j O := by
  simp only [blochCurrentTerm, sumBlochLevelFunctional, sum_sub_distrib]
  rw [← sum_range_sub (fun j ↦ ∑ O ∈ ψ₀.nonzeroBlochPairs,
    blochLevelFunctional ρZ ρY ψ₀ h Dbar Qs j O) k]
  simp only [sum_sub_distrib]
  ring

variable {ρZ ρY ψ₀ h Dbar Qs}

/-- **The setting of the next level on a block, as composites of blocks**: if the maps of the
levels below `j` commute with `T_p`, the block of the `(j + 1)`-fold average is the block of `Q̃_j`
after that of the `j`-fold one (`Representation.IsKerIntertwining.blochBlockMap_comp`), and so for
the restrictions; the hypotheses `S-eq:linear-setting` of the level `j + 1` on the block are those
of the composites. -/
theorem isLinearGaugeSetting_blochBlockMap_comp_seqComp {Ps : ∀ j, Ys j →ₗ[ℝ] Ys (j + 1)} {j : ℕ}
    (hQs : ∀ i < j, (ρZ i).IsKerIntertwining (ρZ (i + 1)) ψ₀ (Qs i))
    (hPs : ∀ i < j, (ρY i).IsKerIntertwining (ρY (i + 1)) ψ₀ (Ps i))
    {O : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (hj1 : IsLinearGaugeSetting
      (blochBlockMap (ρY 0) (ρZ 0) ψ₀ (Dbar 0) O) (blochBlockMap (ρZ 0) (ρZ 0) ψ₀ h O)
      (blochBlockMap (ρZ 0) (ρZ (j + 1)) ψ₀ (seqComp Qs (j + 1)) O)
      (blochBlockMap (ρY 0) (ρY (j + 1)) ψ₀ (seqComp Ps (j + 1)) O)
      (blochBlockMap (ρY (j + 1)) (ρZ (j + 1)) ψ₀ (Dbar (j + 1)) O)) :
    IsLinearGaugeSetting
      (blochBlockMap (ρY 0) (ρZ 0) ψ₀ (Dbar 0) O) (blochBlockMap (ρZ 0) (ρZ 0) ψ₀ h O)
      (blochBlockMap (ρZ j) (ρZ (j + 1)) ψ₀ (Qs j) O ∘ₗ
        blochBlockMap (ρZ 0) (ρZ j) ψ₀ (seqComp Qs j) O)
      (blochBlockMap (ρY j) (ρY (j + 1)) ψ₀ (Ps j) O ∘ₗ
        blochBlockMap (ρY 0) (ρY j) ψ₀ (seqComp Ps j) O)
      (blochBlockMap (ρY (j + 1)) (ρZ (j + 1)) ψ₀ (Dbar (j + 1)) O) := by
  have hQj : (ρZ 0).IsKerIntertwining (ρZ j) ψ₀ (seqComp Qs j) :=
    isIntertwiningMap_seqComp (ρ := fun i ↦ (ρZ i).comp ψ₀.ker.subtype.toMultiplicative) hQs
  have hPj : (ρY 0).IsKerIntertwining (ρY j) ψ₀ (seqComp Ps j) :=
    isIntertwiningMap_seqComp (ρ := fun i ↦ (ρY i).comp ψ₀.ker.subtype.toMultiplicative) hPs
  rwa [seqComp_succ, seqComp_succ, hQj.blochBlockMap_comp, hPj.blochBlockMap_comp] at hj1

/-- **The setting of the step on a block** (Supplement `S-cor:one-step` on the block `O`): if on
the block the levels `j` and `j + 1` satisfy the hypotheses `S-eq:linear-setting`, so does the step
`(Z_j, Δ_j, Ȳ_j, D̄_j, Q̃_j, P̃_j, D̄_{j+1})` of the blocks
(`IsLinearGaugeSetting.isLinearGaugeSetting_levelForm`). -/
theorem isLinearGaugeSetting_levelForm_blochBlockMap {Ps : ∀ j, Ys j →ₗ[ℝ] Ys (j + 1)} {j : ℕ}
    (hQs : ∀ i < j, (ρZ i).IsKerIntertwining (ρZ (i + 1)) ψ₀ (Qs i))
    (hPs : ∀ i < j, (ρY i).IsKerIntertwining (ρY (i + 1)) ψ₀ (Ps i))
    {O : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (hj : IsLinearGaugeSetting
      (blochBlockMap (ρY 0) (ρZ 0) ψ₀ (Dbar 0) O) (blochBlockMap (ρZ 0) (ρZ 0) ψ₀ h O)
      (blochBlockMap (ρZ 0) (ρZ j) ψ₀ (seqComp Qs j) O)
      (blochBlockMap (ρY 0) (ρY j) ψ₀ (seqComp Ps j) O)
      (blochBlockMap (ρY j) (ρZ j) ψ₀ (Dbar j) O))
    (hj1 : IsLinearGaugeSetting
      (blochBlockMap (ρY 0) (ρZ 0) ψ₀ (Dbar 0) O) (blochBlockMap (ρZ 0) (ρZ 0) ψ₀ h O)
      (blochBlockMap (ρZ 0) (ρZ (j + 1)) ψ₀ (seqComp Qs (j + 1)) O)
      (blochBlockMap (ρY 0) (ρY (j + 1)) ψ₀ (seqComp Ps (j + 1)) O)
      (blochBlockMap (ρY (j + 1)) (ρZ (j + 1)) ψ₀ (Dbar (j + 1)) O)) :
    IsLinearGaugeSetting (blochBlockMap (ρY j) (ρZ j) ψ₀ (Dbar j) O)
      (levelForm (blochBlockMap (ρZ 0) (ρZ 0) ψ₀ h O)
        (blochBlockMap (ρZ 0) (ρZ j) ψ₀ (seqComp Qs j) O)
        (blochBlockMap (ρY j) (ρZ j) ψ₀ (Dbar j) O))
      (blochBlockMap (ρZ j) (ρZ (j + 1)) ψ₀ (Qs j) O)
      (blochBlockMap (ρY j) (ρY (j + 1)) ψ₀ (Ps j) O)
      (blochBlockMap (ρY (j + 1)) (ρZ (j + 1)) ψ₀ (Dbar (j + 1)) O) :=
  hj.isLinearGaugeSetting_levelForm
    (isLinearGaugeSetting_blochBlockMap_comp_seqComp hQs hPs hj1)

/-- **The term of the current is the defect of the one-loop factor** (Supplement
`S-eq:current-term` with `S-cor:one-step` on a block): if on the block `O` the averages of the
levels `j` and `j + 1` satisfy the hypotheses `S-eq:linear-setting`, then
`𝒥^{(j)}_O = log Z^{(j)}_O - log Z^{(j)}[h]_O`, where `Z^{(j)}[h]_O` is the one-loop factor of the
step `(Z_j, Δ_j, Ȳ_j, D̄_j, Q̃_j, P̃_j, D̄_{j+1})` on the block (`log_oneLoopFactor_step`): the term
of the current measures how far the normalisation of the step is from the one-loop factor of the
gauge invariant form. -/
theorem blochCurrentTerm_eq_sub_log_oneLoopFactor {Ps : ∀ j, Ys j →ₗ[ℝ] Ys (j + 1)}
    (logZ : ℕ → Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀) → ℝ) {j : ℕ}
    (hQs : ∀ i < j, (ρZ i).IsKerIntertwining (ρZ (i + 1)) ψ₀ (Qs i))
    (hPs : ∀ i < j, (ρY i).IsKerIntertwining (ρY (i + 1)) ψ₀ (Ps i))
    {O : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (hj : IsLinearGaugeSetting
      (blochBlockMap (ρY 0) (ρZ 0) ψ₀ (Dbar 0) O) (blochBlockMap (ρZ 0) (ρZ 0) ψ₀ h O)
      (blochBlockMap (ρZ 0) (ρZ j) ψ₀ (seqComp Qs j) O)
      (blochBlockMap (ρY 0) (ρY j) ψ₀ (seqComp Ps j) O)
      (blochBlockMap (ρY j) (ρZ j) ψ₀ (Dbar j) O))
    (hj1 : IsLinearGaugeSetting
      (blochBlockMap (ρY 0) (ρZ 0) ψ₀ (Dbar 0) O) (blochBlockMap (ρZ 0) (ρZ 0) ψ₀ h O)
      (blochBlockMap (ρZ 0) (ρZ (j + 1)) ψ₀ (seqComp Qs (j + 1)) O)
      (blochBlockMap (ρY 0) (ρY (j + 1)) ψ₀ (seqComp Ps (j + 1)) O)
      (blochBlockMap (ρY (j + 1)) (ρZ (j + 1)) ψ₀ (Dbar (j + 1)) O)) :
    blochCurrentTerm ρZ ρY ψ₀ h Dbar Qs logZ j O = logZ j O -
      Real.log (oneLoopFactor (blochBlockMap (ρY j) (ρZ j) ψ₀ (Dbar j) O)
        (levelForm (blochBlockMap (ρZ 0) (ρZ 0) ψ₀ h O)
          (blochBlockMap (ρZ 0) (ρZ j) ψ₀ (seqComp Qs j) O)
          (blochBlockMap (ρY j) (ρZ j) ψ₀ (Dbar j) O))
        (blochBlockMap (ρZ j) (ρZ (j + 1)) ψ₀ (Qs j) O)
        (blochBlockMap (ρY j) (ρY (j + 1)) ψ₀ (Ps j) O)) := by
  have hQj : (ρZ 0).IsKerIntertwining (ρZ j) ψ₀ (seqComp Qs j) :=
    isIntertwiningMap_seqComp (ρ := fun i ↦ (ρZ i).comp ψ₀.ker.subtype.toMultiplicative) hQs
  rw [blochCurrentTerm, hj.log_oneLoopFactor_step
      (isLinearGaugeSetting_blochBlockMap_comp_seqComp hQs hPs hj1),
    blochLevelFunctional, blochLevelFunctional, seqComp_succ, hQj.blochBlockMap_comp]

end Levels

end CoreLean.WilsonLoop
