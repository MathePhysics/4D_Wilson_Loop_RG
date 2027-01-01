module

public import CoreLean.WilsonLoop.Core.CellEnergyForm
public import CoreLean.WilsonLoop.Core.NearPairExpansion

/-!
# Families of terms which are regular in the chart at the trivial pair

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-smooth`, "The quadratic part": in the chart
`(A, J) ↦ (e^{iaA}, J)` a term of a family is analytic at `0`, and has no part of the first order.
The energy of a cell is then the sum of the second derivatives of the terms at the affine field. The
regular terms of both kinds (Core `def:regular-terms`, `def:derived-terms`) have the two properties,
which are all that this step uses.

## Main definitions

* `RegularFamily.IsNearRegular`: the two properties.

## Main statements

* `RegularFamily.IsRegular.isNearRegular`: the families of regular terms.
* `exists_nearChart_eq_ofCurrent`: the pairs of `e^{iasL}` with their currents in the chart.
* `RegularFamily.IsNearRegular.iteratedDeriv_ofCurrent_eq_secondForm`: the second derivative at
  `(L, 0)` is that of the term along the pairs of `e^{iasL}` with their currents, if `∂^*∂L = 0`.
* `RegularFamily.IsNearRegular.cellEnergy_eq_sum_affineForm`: the energy at a real curvature.

## Implementation notes

`RegularFamily.IsRegular.iteratedDeriv_ofCurrent_eq_secondForm` and
`RegularFamily.IsRegular.cellEnergy_eq_sum_affineForm` (`Core/NearPairExpansion.lean`,
`Core/CellEnergyForm.lean`) are the cases of a family of regular terms. They have their own proofs.

## References

* Core `lem:cell-smooth`, `def:regular-terms`, `def:derived-terms`.
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField Blocks _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The two properties -/

section Chart

variable {n : ℕ} [NeZero n] {π c : CubeGrid n}

/-- **A family of terms is regular in the chart at the trivial pair** (Core, the proof of
`lem:cell-smooth`, "The quadratic part"): the terms in the chart `(A, J) ↦ (e^{iaA}, J)` are
analytic at `0`, with the first derivative `0`. The regular terms of both kinds have this property
(`RegularFamily.IsRegular.isNearRegular`, `RegularFamily.IsRegularAlong.isNearRegular`). -/
structure RegularFamily.IsNearRegular (E : RegularFamily N π c) (hG : G.LieInput) (a : ℂ) :
    Prop where
  /-- The terms are analytic in the chart. -/
  analyticAt : ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X),
    AnalyticAt ℂ (fun v : NearForms n hG ↦ E X (nearChart hG a (π.unionSites X) v) z) 0
  /-- The terms have no part of the first order. -/
  fderiv_eq_zero : ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X),
    fderiv ℂ (fun v : NearForms n hG ↦ E X (nearChart hG a (π.unionSites X) v) z) 0 = 0

/-- A family of regular terms is regular in the chart, if its spaces contain the pairs near the
trivial one. -/
theorem RegularFamily.IsRegular.isNearRegular {E : RegularFamily N π c} {D : PairSets N π}
    {E₀ κ : ℝ} (hE : E.IsRegular G D E₀ κ) (hsimple : G.IsSimple) {hG : G.LieInput} {a : ℂ}
    (hD : ∀ X, ∀ᶠ v in 𝓝 (0 : NearForms n hG), nearChart hG a (π.unionSites X) v ∈ D X) :
    E.IsNearRegular hG a where
  analyticAt X hX _ hz := hE.analyticAt_nearChart_term hX hz (hD X)
  fderiv_eq_zero X hX _ hz := hE.fderiv_nearChart_term_eq_zero hX hz (hD X) hsimple

end Chart

/-! ### The term along an affine field -/

section Term

variable {S : Scales}

/-- The restriction to the real axis of a function of a complex variable has the same derivative. -/
private theorem hasDerivAt_ofReal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {g : ℂ → F}
    {g' : F} (h : HasDerivAt g g' 0) : HasDerivAt (fun t : ℝ ↦ g t) g' 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have h2 := HasDerivAt.scomp_of_eq (0 : ℝ) h h1 Complex.ofReal_zero.symm
  rwa [one_smul] at h2

/-- **The pairs of an affine field with their currents, in the chart** (Core, the proof of
`lem:cell-smooth`, "The quadratic part"): if `∂^*∂L = 0` on the bonds of `Λ`, the pairs
`(e^{iasL}, J(e^{iasL}))` are the values of the chart along an analytic curve through `0` with the
tangent `(L, 0)`. -/
theorem exists_nearChart_eq_ofCurrent [NeZero N] (hG : G.LieInput) (Λ : Finset (Site S.size))
    (ha : (S.spacing 0 : ℂ) ≠ 0) {L : Form1 N S.size} (hL : ∀ μ x, L μ x ∈ G.lieC)
    (hL0 : ∀ b ∈ bondsIn Λ, hessLin (S.spacing 0 : ℂ) hG ha 1 L b.1 b.2 = 0) :
    ∃ Z : ℂ → NearForms S.size hG, (∀ s, AnalyticAt ℂ Z s) ∧ Z 0 = 0 ∧
      HasDerivAt Z (toNearForms hG (L, 0)) 0 ∧
      ∀ s, nearChart hG (S.spacing 0 : ℂ) Λ (Z s) =
        PairOn.ofCurrent (S.spacing 0 : ℂ) hG Λ (expMul (S.spacing 0 : ℂ) (s • L) 1) := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : ℂ → Config N S.size,
    W = fun s ↦ expMul (S.spacing 0 : ℂ) (s • L) 1 := ⟨_, rfl⟩
  have hW0 : W 0 = 1 := by
    funext μ x
    refine Units.ext ?_
    simp [hW, expMul]
  have hWa : ∀ s μ x, AnalyticAt ℂ (fun s ↦ (W s μ x : Mat)) s := fun s μ x ↦ by
    rw [hW]
    exact expMul_family_analyticAt _ (fun _ ↦ 1) (fun s : ℂ ↦ s • L)
      (fun _ _ ↦ analyticAt_const) (fun μ x ↦ analyticAt_id.smul analyticAt_const) μ x
  have hWd : ∀ μ x,
      HasDerivAt (fun s ↦ (W s μ x : Mat)) (((Complex.I * S.spacing 0) • L) μ x) 0 := fun μ x ↦ by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℂ) ((Complex.I * (S.spacing 0 : ℂ)) • L μ x) (0 : ℂ)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h1
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_))
    rw [hW]
    simp only [expMul, Pi.smul_apply, Pi.one_apply, mul_one, expU_val]
    rw [smul_comm]
  have hWC : ∀ s μ x, W s μ x ∈ G.complexified := fun s ↦ by
    rw [hW]
    exact expMul_mem_complexified hG (fun _ _ ↦ G.complexified.one_mem)
      fun μ x ↦ (G.lieCSubmodule hG).smul_mem s (hL μ x)
  -- the current on the bonds of `Λ`
  obtain ⟨K, hK⟩ : ∃ K : ℂ → Form1 N S.size, K = fun s μ x ↦
    if (μ, x) ∈ bondsIn Λ then current (S.spacing 0 : ℂ) hG (W s) μ x else 0 := ⟨_, rfl⟩
  have hKm : ∀ s μ x, K s μ x ∈ G.lieC := fun s μ x ↦ by
    rw [hK]
    dsimp only
    split_ifs with h
    · exact (PairOn.memComplexified_ofCurrent _ _ (hWC s) ⟨(μ, x), h⟩).2
    · exact (G.lieCSubmodule hG).zero_mem
  have hKa : ∀ s, AnalyticAt ℂ K s := fun s ↦ by
    have h1 := analyticAt_current (S.spacing 0 : ℂ) hG (hWa s)
    refine analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun x ↦ ?_
    rw [hK]
    by_cases h : (μ, x) ∈ bondsIn Λ
    · simp only [h, ite_true]
      exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h1 μ) x
    · simp only [h, ite_false]
      exact analyticAt_const
  have hKr : HasDerivAt (fun t : ℝ ↦ K t) 0 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ current (S.spacing 0 : ℂ) hG (W t))
        (currentDerivOne (S.spacing 0 : ℂ) hG ((Complex.I * S.spacing 0) • L)) 0 :=
      hasDerivAt_current_of_eq_one (c := fun t : ℝ ↦ W t) (S.spacing 0 : ℂ) hG
        (fun μ x ↦ hasDerivAt_ofReal (hWd μ x)) (by rw [Complex.ofReal_zero, hW0])
    rw [currentDerivOne_I_mul_smul_of_mem (S.spacing 0 : ℂ) hG ha hL] at h0
    refine hasDerivAt_pi.2 fun μ ↦ hasDerivAt_pi.2 fun x ↦ ?_
    rw [hK]
    by_cases h : (μ, x) ∈ bondsIn Λ
    · simp only [h, ite_true]
      have h2 := hasDerivAt_pi.1 (hasDerivAt_pi.1 h0 μ) x
      rwa [hL0 _ h] at h2
    · simp only [h, ite_false]
      exact hasDerivAt_const _ _
  have hKd : HasDerivAt K 0 0 := by
    have h1 := (hKa 0).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ K t) (deriv K 0) 0 := hasDerivAt_ofReal h1
    rwa [h2.unique hKr] at h1
  obtain ⟨Z, hZ⟩ : ∃ Z : ℂ → NearForms S.size hG,
    Z = fun s ↦ toNearForms hG (s • L, K s) := ⟨_, rfl⟩
  have hK0 : K 0 = 0 := by
    funext μ x
    rw [hK]
    simp [hW0]
  have hZ0 : Z 0 = 0 := by
    rw [hZ]
    simp only [zero_smul, hK0]
    exact map_zero _
  have hZa : ∀ s, AnalyticAt ℂ Z s := fun s ↦ by
    rw [hZ]
    exact ((toNearForms hG).analyticAt _).comp ((analyticAt_id.smul analyticAt_const).prod (hKa s))
  have hZd : HasDerivAt Z (toNearForms hG (L, 0)) 0 := by
    rw [hZ]
    have h1 : HasDerivAt (fun s : ℂ ↦ s • L) L 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const L
    exact (toNearForms hG).hasFDerivAt.comp_hasDerivAt (0 : ℂ) (h1.prodMk hKd)
  have hZc : ∀ s, nearChart hG (S.spacing 0 : ℂ) Λ (Z s) =
      PairOn.ofCurrent (S.spacing 0 : ℂ) hG Λ (W s) := fun s ↦ by
    rw [hZ]
    dsimp only
    rw [nearChart_toNearForms (P := (s • L, K s)) hG _
      (fun b _ ↦ (G.lieCSubmodule hG).smul_mem s (hL b.1 b.2)) (fun b _ ↦ hKm s b.1 b.2)]
    unfold nearPair PairOn.ofCurrent PairOn.ofConfig
    congr 1 <;> funext b
    · rw [hW]
      simp [expMul]
    · rw [hK]
      exact ite_eq_left b.2
  exact ⟨Z, hZa, hZ0, hZd, fun s ↦ (hZc s).trans (by rw [hW])⟩

/-- **The term along the pairs of an affine field with their currents** (Core, the proof of
`lem:cell-smooth`, "The quadratic part"): if `∂^*∂L = 0` on the bonds of `X`, then the tangent of
the current of `e^{iasL}` at `s = 0` vanishes there, so that the second derivative of the term along
`s ↦ (e^{iasL}, J(e^{iasL}))` is that of the chart at `(L, 0)`. -/
theorem RegularFamily.IsNearRegular.iteratedDeriv_ofCurrent_eq_secondForm [NeZero N]
    {π c : CubeGrid S.size} {E : RegularFamily N π c} {hG : G.LieInput}
    (hE : E.IsNearRegular hG (S.spacing 0 : ℂ)) {X : Finset π.Idx}
    (hX : X ∈ Cubes.domains π.num) {z : c.Idx} (hz : z ∈ c.pointsIn (π.unionSites X))
    (ha : (S.spacing 0 : ℂ) ≠ 0) {L : Form1 N S.size} (hL : ∀ μ x, L μ x ∈ G.lieC)
    (hL0 : ∀ b ∈ bondsIn (π.unionSites X), hessLin (S.spacing 0 : ℂ) hG ha 1 L b.1 b.2 = 0) :
    ContDiffAt ℝ 2 (fun s : ℝ ↦ E X (PairOn.ofCurrent (S.spacing 0 : ℂ) hG (π.unionSites X)
        (expMul (S.spacing 0 : ℂ) ((s : ℂ) • L) 1)) z) 0 ∧
      iteratedDeriv 2 (fun s : ℝ ↦ E X (PairOn.ofCurrent (S.spacing 0 : ℂ) hG (π.unionSites X)
        (expMul (S.spacing 0 : ℂ) ((s : ℂ) • L) 1)) z) 0 =
        fderiv ℂ (fderiv ℂ (fun v : NearForms S.size hG ↦
            E X (nearChart hG (S.spacing 0 : ℂ) (π.unionSites X) v) z)) 0
          (toNearForms hG (L, 0)) (toNearForms hG (L, 0)) := by
  obtain ⟨Z, hZa, hZ0, hZd, hZc⟩ := exists_nearChart_eq_ofCurrent hG (π.unionSites X) ha hL hL0
  obtain ⟨f, hf⟩ : ∃ f, f = fun v : NearForms S.size hG ↦
    E X (nearChart hG (S.spacing 0 : ℂ) (π.unionSites X) v) z := ⟨_, rfl⟩
  have hfa : AnalyticAt ℂ f 0 := hf ▸ hE.analyticAt X hX z hz
  have e : (fun s : ℝ ↦ E X (PairOn.ofCurrent (S.spacing 0 : ℂ) hG (π.unionSites X)
        (expMul (S.spacing 0 : ℂ) ((s : ℂ) • L) 1)) z) =
      fun s : ℝ ↦ (f ∘ Z) ((s : ℂ) • (1 : ℂ)) := funext fun s ↦ by
    rw [hf, smul_eq_mul, mul_one, Function.comp_apply, hZc]
  have hg : AnalyticAt ℂ (f ∘ Z) 0 := hfa.comp_of_eq (hZa 0) hZ0
  obtain ⟨h1, h2⟩ := iteratedDeriv_two_line hg (1 : ℂ)
  rw [e, ← hf]
  refine ⟨h1, h2.trans ?_⟩
  have hfe : ∀ᶠ y in 𝓝 (Z 0), AnalyticAt ℂ f y := by rw [hZ0]; exact hfa.eventually_analyticAt
  rw [iteratedFDeriv_two_comp_analytic hfe (Eventually.of_forall hZa), hZ0, hf,
    hE.fderiv_eq_zero X hX z hz, ← hf, iteratedFDeriv_two_apply, hZd.hasFDerivAt.fderiv]
  simp

end Term

/-! ### The energy of a cell -/

namespace RegularFamily

/-- **The terms of a cell along a real affine field** (Core, the proof of `lem:cell-smooth`, "The
quadratic part"): along the pairs of `e^{iasL^{F̂}}` with their currents a term of a domain in the
cube of half the side of the torus about the cell is twice differentiable at `s = 0`, and its second
derivative there is that of the chart at `L^{F̂}`. -/
theorem IsNearRegular.iteratedDeriv_constCurvatureForm [NeZero N] {hG : G.LieInput} {S : Scales}
    {π c : CubeGrid S.size} {E : RegularFamily N π c} (hE : E.IsNearRegular hG (S.spacing 0 : ℂ))
    (h32 : 32 * π.side ≤ S.size) {b : π.Idx} {x₀ : Site S.size} (hx₀ : x₀ ∈ π.sites b)
    {K : Fin 4 → Fin 4 → Mat} (hK : ∀ κ ν, K κ ν ∈ G.lie) {X : Finset π.Idx}
    (hX : X ∈ Cubes.domains π.num) {z : c.Idx} (hz : z ∈ c.pointsIn (π.unionSites X))
    (hXQ : π.unionSites X ⊆ siteBox (π.centre b) (S.size / 4)) :
    ContDiffAt ℝ 2 (fun s : ℝ ↦ E X (PairOn.ofCurrent (S.spacing 0 : ℂ) hG (π.unionSites X)
        (expMul (S.spacing 0 : ℂ) ((s : ℂ) • constCurvatureForm (S.spacing 0) x₀ K) 1)) z) 0 ∧
      iteratedDeriv 2 (fun s : ℝ ↦ E X (PairOn.ofCurrent (S.spacing 0 : ℂ) hG (π.unionSites X)
        (expMul (S.spacing 0 : ℂ) ((s : ℂ) • constCurvatureForm (S.spacing 0) x₀ K) 1)) z) 0 =
      E.affineForm hG (S.spacing 0) x₀ K X z := by
  have hs1 := π.side_pos
  have ha' : (S.spacing 0 : ℂ) ≠ 0 := by exact_mod_cast (S.spacing_pos 0).ne'
  refine hE.iteratedDeriv_ofCurrent_eq_secondForm hX hz ha'
    (fun μ x ↦ G.lie_subset_lieC (constCurvatureForm_mem_lie hG hK μ x)) fun d hd ↦
      hessLin_constCurvatureForm hG ha' (R := S.size / 4 + π.side) ?_ (by omega) d.1
  have h1 := mem_siteBox.1 (hXQ (mem_bondsIn.1 hd).1)
  have h2 := mem_siteBox.1 (CubeGrid.sites_subset_siteBox b hx₀)
  have h3 := dinf_triangle d.2 (π.centre b) x₀
  rw [dinf_comm (π.centre b) x₀] at h3
  omega

/-- **The energy of a cell at a real curvature is the sum of the second derivatives of the terms**
(Core, the proof of `lem:cell-smooth`, "The quadratic part"), and the sum of the cell is twice
differentiable along the affine field. -/
theorem IsNearRegular.cellEnergy_eq_sum_affineForm [NeZero N] {hG : G.LieInput} {S : Scales}
    {π c : CubeGrid S.size} {E : RegularFamily N π c} {β : ℝ}
    (hE : (E.subAction β).IsNearRegular hG (S.spacing 0 : ℂ)) (hs : c.side ≤ π.side)
    (h32 : 32 * π.side ≤ S.size) {b : π.Idx} {x₀ : Site S.size} (hx₀ : x₀ ∈ π.sites b)
    {K : Fin 4 → Fin 4 → Mat} (hK : ∀ κ ν, K κ ν ∈ G.lie) :
    ContDiffAt ℝ 2 (fun s : ℝ ↦ E.cellSum (S.spacing 0) hG β
        (siteBox (π.centre b) (S.size / 4)) (π.sites b)
        (expMul (S.spacing 0 : ℂ) ((s : ℂ) • constCurvatureForm (S.spacing 0) x₀ K) 1)) 0 ∧
      E.cellEnergy (S.spacing 0) hG β (siteBox (π.centre b) (S.size / 4)) (π.sites b) x₀ K =
        ∑ z ∈ c.pointsIn (π.sites b), ∑ X ∈ Cubes.domains π.num with
          z ∈ c.pointsIn (π.unionSites X) ∧
            π.unionSites X ⊆ siteBox (π.centre b) (S.size / 4),
          (E.subAction β).affineForm hG (S.spacing 0) x₀ K X z := by
  have hs1 := π.side_pos
  have hterm := fun (z : c.Idx) X (hX : X ∈ (Cubes.domains π.num).filter fun X ↦
      z ∈ c.pointsIn (π.unionSites X) ∧ π.unionSites X ⊆ siteBox (π.centre b) (S.size / 4)) ↦
    have h := mem_filter.1 hX
    hE.iteratedDeriv_constCurvatureForm h32 hx₀ hK h.1 h.2.1 h.2.2
  have hsum := fun z ↦ iteratedDeriv_two_sum _ fun X hX ↦ (hterm z X hX).1
  have htot := iteratedDeriv_two_sum (c.pointsIn (π.sites b)) fun z _ ↦ (hsum z).1
  have e := funext fun s : ℝ ↦ E.cellSum_siteBox_eq_sum_sumIn hs (by omega) (S.spacing 0) hG β b
    (expMul (S.spacing 0 : ℂ) ((s : ℂ) • constCurvatureForm (S.spacing 0) x₀ K) 1)
  unfold cellEnergy
  rw [e]
  refine ⟨htot.1, htot.2.trans (sum_congr rfl fun z _ ↦ (hsum z).2.trans ?_)⟩
  exact sum_congr rfl fun X hX ↦ (hterm z X hX).2

end RegularFamily

end CoreLean.WilsonLoop

end
