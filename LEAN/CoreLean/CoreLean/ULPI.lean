module

public import CoreLean.BlockInverseWalksFinal
public import CoreLean.GD14
public import CoreLean.VW4d1
public import CoreLean.ULPF
public import CoreLean.ULPH

@[expose] public section

/-!
# `lem:unit-localised-positivity`(ii) and the inverse

* `ulp_inverse_of_pos`: an operator on a space of functions on `S` with values in `𝔤^c` which agrees on `S` with an
  operator `F` with `Re⟨μ, Fμ⟩_h ≥ a‖μ‖²` is invertible, with `a²‖μ‖² ≤ ‖𝒜μ‖²` (`ulp_inverse`);
* `unit_localised_positivity_i_inverse`: the last sentence of the lemma for the operator `Γ_{J,K'}` of (i);
* `unit_localised_positivity_ii`: (ii) at a quadruple on `Y(σ)` admissible for `𝔔_{ΓX}`, with `s` vanishing on
  `σ₀ \ σ`, `|s(Δ)| ≤ e^{κ₁}`, `δ_IM ≥ 2¹⁴κ₁`, the distance `D` of the first ends of the bonds of `S` from the cubes
  `□̃'^{r+9}` which meet a cube of `σ₀`, and `eq:localised-positivity-parameters`: the positivity with `γ_f/4`,
  `eq:localised-difference`, and the inverse;
* `localised_difference_part`: the last statement of (ii), for a set `S' ⊂ S` whose bonds alone satisfy the condition
  on `D`, with `D/4` in the place of `D/2`.

The proof of (ii) is the core's: the walks which meet no cube of `σ₀` have `s_ι = 1` and lie in `Y_c`, which contains
`□̃^{R_W+9}` for the cubes with `S_□ ≠ ∅` (otherwise the hypothesis on `D` at `z = c₋` gives `0 ≥ D`), so that (i)
applies with `Y = Y_c`; the other walks have `d_ω(c₋, c'₋) ≥ 2D` (`far_of_dist`), so that `lem:parameter-walks` bounds
their entries (`ulp_param_ops`), and the test of Schur bounds the difference (`kernel_pair_le`, `kernel_image_le`).
-/

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity SmallFieldBlocks SFBounds
  BlockFormDirichlet RetainedUnit MultiscaleAverages SequenceOperators CompressedInverse ConcretePairing RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The inverse from the positivity**: an operator `𝒜` on a space `V` of functions supported on `R` with values in
`𝔤^c`, which agrees on `R` with an operator `F` such that `a‖μ‖² ≤ Re⟨μ, Fμ⟩_h` for these functions, is bijective, with
`a²‖μ‖² ≤ ‖𝒜μ‖²`, that is, `‖𝒜⁻¹‖₂ ≤ a⁻¹`. -/
theorem ulp_inverse_of_pos {S : SeqDom} (R : Set (LBond S)) (F : (LBond S → Mat) → (LBond S → Mat)) {a : ℝ}
    (ha : 0 < a)
    (hF : ∀ μ : LBond S → Mat, (∀ c, μ c ∈ G.lieC) → (∀ c, c ∉ R → μ c = 0) →
      a * ∑ c, hs2 (μ c) ≤ (∑ c ∈ Finset.univ.filter (· ∈ R), ntr ((μ c)ᴴ * F μ c)).re)
    (V : Submodule ℂ (LBond S → Mat)) (hV : ∀ μ ∈ V, (∀ c, μ c ∈ G.lieC) ∧ ∀ c, c ∉ R → μ c = 0)
    (A : V →ₗ[ℂ] V) (hA : ∀ μ : V, ∀ c ∈ R, (A μ : LBond S → Mat) c = F μ c) :
    Function.Bijective A ∧
      ∀ μ : V, a ^ 2 * ∑ c, hs2 ((μ : LBond S → Mat) c) ≤ ∑ c, hs2 ((A μ : LBond S → Mat) c) := by
  set Rf := Finset.univ.filter (· ∈ R) with hRf
  have hV' : ∀ μ ∈ V, ∀ c ∉ Rf, μ c = 0 := fun μ hμ c hc =>
    (hV μ hμ).2 c fun h => hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hsum : ∀ μ ∈ V, ∑ c, hs2 (μ c) = ∑ c ∈ Rf, hs2 (μ c) := fun μ hμ =>
    sum_hs2_filter R μ (hV μ hμ).2
  have hpos : ∀ μ : V, a * ∑ c ∈ Rf, hs2 ((μ : LBond S → Mat) c) ≤
      (∑ c ∈ Rf, ntr (((μ : LBond S → Mat) c)ᴴ * ((A μ : V) : LBond S → Mat) c)).re := fun μ => by
    have h := hF μ (hV μ μ.2).1 (hV μ μ.2).2
    rw [hsum μ μ.2] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun c hc => by rw [hA μ c (Finset.mem_filter.1 hc).2]
  obtain ⟨hbij, hb⟩ := ulp_inverse Rf V hV' A ha hpos
  refine ⟨hbij, fun μ => ?_⟩
  rw [hsum μ μ.2, hsum (A μ) (A μ).2]
  exact hb μ

/-- **The last statement of `lem:unit-localised-positivity`(ii)**: if only the first ends of the bonds of a set
`S' ⊂ S` (bonds of one layer) satisfy the condition on `D`, then `‖1_{S'}(Γ_S(s) - Γ_{J,K'})‖₂` is at most the right
side of `eq:localised-difference` with `D/4` in the place of `D/2`. -/
theorem localised_difference_part {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
    {ΩD : Set (Tor (ellT T.L T.mT))} {hD : GridDirichlet T hM hR ΩD} {RW : ℕ}
    (hsep : 27 * ((20 + 2 * RW) * T.L) ≤ T.R) {𝔔 𝔔X : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
    (hX : ∀ q r, 𝔔X q r ⊆ 𝔔 q r) {I : Type} (ω : I → RWalk hD RW) (b : I → ℝ)
    (K : I → Quad T N → (LBond T → Mat) →L[ℂ] (LBond T → Mat)) {CU δU : ℝ} (hCU : 0 ≤ CU) (hδU : 0 < δU)
    (hK : IsWalkFamily G (dataKind T) (dataKind T) 𝔔 CU 0 δU ω b K) {I' : Type} (ω' : I' → RWalk hD RW)
    (b' : I' → ℝ) (K' : I' → Quad T N → (LBond T → Mat) →L[ℂ] (LBond T → Mat)) {CIγ δI : ℝ} (hCIγ : 0 ≤ CIγ)
    (hδI : 0 < δI) (hK' : IsWalkFamily G (dataKind T) (dataKind T) 𝔔X CIγ 0 δI ω' b' K') (hδIU : δI ≤ δU)
    (h4L : 4 < T.L) {m nT : ℕ} (hMw : (20 + 2 * RW) * T.L * T.L ^ T.mM ≤ T.L ^ m) (hnT : T.Ω (nT + 1) = ∅)
    (hmn : m + nT ≤ T.mT + T.k) (Yc : Set (Tor (ellT T.L T.mT))) (σ : Finset (Tor (ellT T.L T.mT)))
    (s : Tor (ellT T.L T.mT) → ℂ) {κp : ℝ} (hκ : 0 ≤ κp) (hδM : 2 ^ 14 * κp ≤ δI * (T.L : ℝ) ^ m)
    (hs : ∀ c ∈ paramCubes (S := T) m nT Yc, ‖s c‖ ≤ Real.exp κp)
    (hs0 : ∀ c ∈ paramCubes (S := T) m nT Yc, c ∉ σ → s c = 0)
    (Sset S' : Set (LBond T)) (n : ℕ) (hRn : ∀ c ∈ Sset, c.1.1 = n) (hS' : S' ⊆ Sset) {D : ℝ} (hD0 : 0 ≤ D)
    (hDist : ∀ c ∈ S', ∀ q' : Cube T hM hR, (toDomainsDirichlet T hM hR hD).InD q' →
      ∀ r ≤ RW, (∃ x ∈ enl q' (r + 9), ∃ c0 ∈ paramCubes (S := T) m nT Yc,
        T.ef x ∈ cell (piSide (S := T) m nT) c0) → ∀ z ∈ enl q' (r + 9), D ≤ T.dF (cm c) z)
    (hr3 : (T.toContSeq).r1 (1 / 2) (δI / 4) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (Φ : Quad T N) (hΦ : Admissible hD RW 𝔔X (YSigma (S := T) m nT Yc σ) Φ)
    (μ : LBond T → Mat) (hμ : ∀ c, c ∉ Sset → μ c = 0) :
    ∑ c ∈ Finset.univ.filter (· ∈ S'), hs2 ((opParam (S := T) m nT Yc ω K s Φ μ +
        opParam (S := T) m nT Yc ω' K' s Φ μ -
        ((∑' ι : {ι | meetCells (S := T) m nT Yc (ω ι) = ∅}, K ι.1 Φ) +
          ∑' κ : {κ | meetCells (S := T) m nT Yc (ω' κ) = ∅}, K' κ.1 Φ) μ) c) ≤
      (4 * Real.sqrt N * (T.toContSeq).c1 (1 / 2) (δI / 4) * countND RW * (CU + CIγ) * Real.exp (16 * κp) *
        Real.exp (-(δI / 4 * D))) ^ 2 * ∑ c, hs2 (μ c) := by
  have hRM : T.L ≤ T.R * T.L ^ T.mM := L_le_RM hR
  set Rf := Finset.univ.filter (· ∈ Sset) with hRf
  set Rf' := Finset.univ.filter (· ∈ S') with hRf'
  obtain ⟨Dc, hdec, hent⟩ := ulp_param_ops hsep hX ω b K hCU hδU hK ω' b' K' hCIγ hδI hK' hδIU h4L hMw hnT hmn Yc σ
    s hκ hδM hs hs0 Φ hΦ
  set ε := countND RW * (CU + CIγ) * Real.exp (16 * κp) * Real.exp (-(δI / 4 * D)) with hε
  have hND : (0 : ℝ) ≤ countND RW := by unfold countND; positivity
  have hε0 : 0 ≤ ε := mul_nonneg (mul_nonneg (mul_nonneg hND (add_nonneg hCU hCIγ)) (Real.exp_pos _).le)
    (Real.exp_pos _).le
  set c1 := (T.toContSeq).c1 (1 / 2) (δI / 4) with hc1def
  have hentS : ∀ c ∈ Rf', ∀ c' ∈ Rf, ∀ Z, ‖entry Dc c c' Z‖ ≤
      ε * Real.exp (-(δI / 4 * T.dF (cm c) (cm c'))) * ‖Z‖ := fun c hc c' _ Z => by
    have hc' := (Finset.mem_filter.1 hc).2
    have hfar : ∀ {I₀ : Type} (ω₀ : I₀ → RWalk hD RW) ι, (meetCells (S := T) m nT Yc (ω₀ ι)).Nonempty →
        2 * (D / 2) ≤ (ω₀ ι).dist (cm c) (cm c') := fun ω₀ ι hne => by
      have h := far_of_dist (ω₀ ι) hne (cm c) (cm c') (A := D) (B := 0) fun q' hq' r hr hmeet z hz =>
        ⟨hDist c hc' q' hq' r hr hmeet z hz, T.dF_nonneg _ _⟩
      linarith
    have h := hent c c' (E := D / 2) (by positivity) (hfar ω) (hfar ω') Z
    rw [show δI / 2 * (D / 2) = δI / 4 * D by ring] at h
    exact h
  have hrow : ∀ c ∈ Rf', ∑ c' ∈ Rf, ε * Real.exp (-(δI / 4 * T.dF (cm c) (cm c'))) ≤ ε * (4 * c1) :=
    fun c hc => by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hε0
      refine le_trans (Finset.sum_le_sum fun c' _ => Real.exp_le_exp.2 ?_)
        (row_sum_dF Sset n hRn hRM (by positivity) hr3 c (hS' (Finset.mem_filter.1 hc).2))
      have := T.dF_nonneg (cm c) (cm c')
      nlinarith
  have hcol : ∀ c' ∈ Rf, ∑ c ∈ Rf', ε * Real.exp (-(δI / 4 * T.dF (cm c) (cm c'))) ≤ ε * (4 * c1) :=
    fun c' hc' => by
      have hsub : Rf' ⊆ Rf := fun c hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, hS' (Finset.mem_filter.1 hc).2⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hε0
      refine le_trans (Finset.sum_le_sum fun c _ => Real.exp_le_exp.2 ?_)
        (row_sum_dF Sset n hRn hRM (by positivity) hr3 c' (Finset.mem_filter.1 hc').2)
      rw [T.dF_comm]
      have := T.dF_nonneg (cm c') (cm c)
      nlinarith
  have hμR : ∀ c ∉ Rf, μ c = 0 := fun c hc => hμ c fun h => hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have himage : ∀ c, (opParam (S := T) m nT Yc ω K s Φ μ + opParam (S := T) m nT Yc ω' K' s Φ μ -
      ((∑' ι : {ι | meetCells (S := T) m nT Yc (ω ι) = ∅}, K ι.1 Φ) +
        ∑' κ : {κ | meetCells (S := T) m nT Yc (ω' κ) = ∅}, K' κ.1 Φ) μ) c =
      ∑ c' ∈ Rf, entryL Dc c c' (μ c') := fun c => by
    rw [hdec μ, add_sub_cancel_left, apply_eq_sum_entry_supp Dc Rf μ hμR c]
    simp only [entryL_apply]
  have h := kernel_image_le Rf' Rf (fun c c' Z => entryL Dc c c' Z)
    (fun c c' => ε * Real.exp (-(δI / 4 * T.dF (cm c) (cm c')))) (fun c c' => by positivity)
    (fun c hc c' hc' Z => by rw [entryL_apply]; exact hentS c hc c' hc' Z) hrow hcol μ
  rw [Finset.sum_congr rfl fun c _ => congrArg hs2 (himage c), sum_hs2_filter Sset μ hμ]
  refine h.trans (le_of_eq ?_)
  rw [hε]
  have hN : Real.sqrt (N : ℝ) ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
  linear_combination (-16 * c1 ^ 2 * (countND RW * (CU + CIγ) * Real.exp (16 * κp) *
    Real.exp (-(δI / 4 * D))) ^ 2 * ∑ c' ∈ Rf, hs2 (μ c')) * hN

section Main

variable (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
  (hC : RetainedBaseCells (oldSeq S n) mw)

include hn

local notation "WT" => walkSeq S n mw hmw hC

/-- **`lem:unit-localised-positivity`(ii)** (see the module documentation). -/
theorem unit_localised_positivity_ii (hG : G.LieInput) {hM : 12 ≤ (WT).L ^ (WT).mM} {hR : 12 * (WT).L ≤ (WT).R}
    {ΩD : Set (Tor (ellT (WT).L (WT).mT))} (hD : GridDirichlet (WT) hM hR ΩD) [Fact (S.IsWide ΩD)] (hR3 : 3 ≤ S.R) {RW : ℕ}
    (hsep : 27 * ((20 + 2 * RW) * (WT).L) ≤ (WT).R)
    (𝔔 𝔔' 𝔔X : DomFamily (S := WT) (hM := hM) (hR := hR) (N := N))
    (hX : ∀ q r, 𝔔X q r ⊆ 𝔔 q r) (hX' : ∀ q r, 𝔔X q r ⊆ 𝔔' q r)
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (hSb : Sb ⊆ bStarO S n)
    {I : Type} (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad (WT) N → (LBond (WT) → Mat) →L[ℂ] (LBond (WT) → Mat))
    {CU δU : ℝ} (hCU : 0 ≤ CU) (hδU : 0 < δU) (hK : IsWalkFamily G (dataKind (WT)) (dataKind (WT)) 𝔔 CU 0 δU ω b K)
    (hlong : ∀ q : Cube (WT) hM hR, (toDomainsDirichlet (WT) hM hR hD).InD q → (q.1 : ℕ) = n →
      ∀ ι, ¬ (ω ι).X ⊆ enl q (RW - 20 * (WT).L) → ∀ Φ, Admissible hD RW 𝔔 (ω ι).X Φ →
        ∀ c ∈ ulpSq S mw hmw hC Sb q, ∀ c' ∈ ulpSq S mw hmw hC Sb q, ∀ Z,
          ‖entry (K ι Φ) c c' Z‖ ≤ b ι * Real.exp (-(11 * δU * ((WT).L : ℝ) ^ (WT).mM)) *
            Real.exp (-(δU / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖)
    {γf : ℝ} (hγf : 0 < γf)
    (hpos : ∀ q : Cube (WT) hM hR, (toDomainsDirichlet (WT) hM hR hD).InD q → (q.1 : ℕ) = n →
      ∀ Φ, Admissible hD RW 𝔔' (enl q (RW + 9)) Φ →
      ∀ ν : LBond (WT) → Mat, (∀ c, ν c ∈ G.lieC) → (∀ c, c ∉ ulpSq S mw hmw hC Sb q → ν c = 0) →
        3 / 4 * γf * ∑ c, hs2 (ν c) ≤ (∑ c ∈ Finset.univ.filter (· ∈ ulpSq S mw hmw hC Sb q),
          ntr ((ν c)ᴴ * ((restrBonds (ulpSq S mw hmw hC Sb q)).comp ((((0 : ℝ) : ℂ) •
            ContinuousLinearMap.id ℂ (LBond (WT) → Mat) +
            ∑' ι : {ι : I | (ω ι).X ⊆ enl q (RW - 20 * (WT).L)}, K ι.1 Φ).comp
              (restrBonds (ulpSq S mw hmw hC Sb q)))) ν c)).re)
    {I' : Type} (ω' : I' → RWalk hD RW) (b' : I' → ℝ)
    (K' : I' → Quad (WT) N → (LBond (WT) → Mat) →L[ℂ] (LBond (WT) → Mat))
    {CIγ δI : ℝ} (hCIγ : 0 ≤ CIγ) (hδI : 0 < δI)
    (hK' : IsWalkFamily G (dataKind (WT)) (dataKind (WT)) 𝔔X CIγ 0 δI ω' b' K')
    (hc1 : 4 * Real.sqrt N * countND RW * CU * ((WT).toContSeq).c1 (1 / 2) (δU / 2) *
      Real.exp (-(11 * δU * ((WT).L : ℝ) ^ (WT).mM)) ≤ γf / 8)
    (hc2 : 96 * Real.sqrt N * countND RW ^ 2 * (Cpu (WT).L * ((WT).L : ℝ) ^ 2 * (WT).L) ^ 2 * CU *
      ((WT).toContSeq).c1 (1 / 2) (δU / 2) ≤ γf * δU ^ 2 * (((WT).L : ℝ) ^ (WT).mM) ^ 2)
    (hc3 : 32 * Real.sqrt N * countND RW * CIγ * ((WT).toContSeq).c1 (1 / 2) δI ≤ γf)
    (hδIU : δI ≤ δU) (h4L : 4 < (WT).L) {m nT : ℕ} (hMw : (20 + 2 * RW) * (WT).L * (WT).L ^ (WT).mM ≤ (WT).L ^ m)
    (hnT : (WT).Ω (nT + 1) = ∅) (hmn : m + nT ≤ (WT).mT + (WT).k) (Yc : Set (Tor (ellT (WT).L (WT).mT)))
    (σ : Finset (Tor (ellT (WT).L (WT).mT))) (s : Tor (ellT (WT).L (WT).mT) → ℂ) {κp : ℝ} (hκ : 0 ≤ κp)
    (hδM : 2 ^ 14 * κp ≤ δI * ((WT).L : ℝ) ^ m)
    (hs : ∀ c ∈ paramCubes (S := WT) m nT Yc, ‖s c‖ ≤ Real.exp κp)
    (hs0 : ∀ c ∈ paramCubes (S := WT) m nT Yc, c ∉ σ → s c = 0) {D : ℝ} (hD0 : 0 < D)
    (hDist : ∀ c ∈ ulpS S mw hmw hC Sb, ∀ q' : Cube (WT) hM hR, (toDomainsDirichlet (WT) hM hR hD).InD q' →
      ∀ r ≤ RW, (∃ x ∈ enl q' (r + 9), ∃ c0 ∈ paramCubes (S := WT) m nT Yc,
        (WT).ef x ∈ cell (piSide (S := WT) m nT) c0) → ∀ z ∈ enl q' (r + 9), D ≤ (WT).dF (cm c) z)
    (hc4 : 32 * Real.sqrt N * countND RW * (CU + CIγ) * ((WT).toContSeq).c1 (1 / 2) (δI / 4) *
      Real.exp (16 * κp) * Real.exp (-(δI / 2 * D)) ≤ γf)
    (hr3 : ((WT).toContSeq).r1 (1 / 2) (δI / 4) ≤ (((WT).R * (WT).L ^ (WT).mM : ℕ) : ℝ))
    (Φ : Quad (WT) N) (hΦ : Admissible hD RW 𝔔X (YSigma (S := WT) m nT Yc σ) Φ) :
    -- the positivity with `γ_f/4`
    (∀ μ : LBond (WT) → Mat, (∀ c, μ c ∈ G.lieC) → (∀ c, c ∉ ulpS S mw hmw hC Sb → μ c = 0) →
      1 / 4 * γf * ∑ c, hs2 (μ c) ≤
        (∑ c ∈ Finset.univ.filter (· ∈ ulpS S mw hmw hC Sb), ntr ((μ c)ᴴ *
          (opParam (S := WT) m nT Yc ω K s Φ μ + opParam (S := WT) m nT Yc ω' K' s Φ μ) c)).re) ∧
    -- `eq:localised-difference`
    (∀ μ : LBond (WT) → Mat, (∀ c, c ∉ ulpS S mw hmw hC Sb → μ c = 0) →
      ∑ c ∈ Finset.univ.filter (· ∈ ulpS S mw hmw hC Sb), hs2 ((opParam (S := WT) m nT Yc ω K s Φ μ +
          opParam (S := WT) m nT Yc ω' K' s Φ μ -
          ((∑' ι : {ι | meetCells (S := WT) m nT Yc (ω ι) = ∅}, K ι.1 Φ) +
            ∑' κ : {κ | meetCells (S := WT) m nT Yc (ω' κ) = ∅}, K' κ.1 Φ) μ) c) ≤
        (4 * Real.sqrt N * ((WT).toContSeq).c1 (1 / 2) (δI / 4) * countND RW * (CU + CIγ) * Real.exp (16 * κp) *
          Real.exp (-(δI / 2 * D))) ^ 2 * ∑ c, hs2 (μ c)) ∧
    -- the inverse
    (∀ V : Submodule ℂ (LBond (WT) → Mat),
      (∀ μ ∈ V, (∀ c, μ c ∈ G.lieC) ∧ ∀ c, c ∉ ulpS S mw hmw hC Sb → μ c = 0) →
      ∀ A : V →ₗ[ℂ] V, (∀ μ : V, ∀ c ∈ ulpS S mw hmw hC Sb, (A μ : LBond (WT) → Mat) c =
        (opParam (S := WT) m nT Yc ω K s Φ μ + opParam (S := WT) m nT Yc ω' K' s Φ μ) c) →
      Function.Bijective A ∧ ∀ μ : V, (γf / 4) ^ 2 * ∑ c, hs2 ((μ : LBond (WT) → Mat) c) ≤
        ∑ c, hs2 ((A μ : LBond (WT) → Mat) c)) := by
  set Sset := ulpS S mw hmw hC Sb with hSsetdef
  set Rf := Finset.univ.filter (· ∈ Sset) with hRf
  have hRM : (WT).L ≤ (WT).R * (WT).L ^ (WT).mM := L_le_RM hR
  have hND : (0 : ℝ) ≤ countND RW := by unfold countND; positivity
  have hRn : ∀ c ∈ Sset, c.1.1 = n := fun c hc => by
    rw [hSsetdef] at hc; obtain ⟨b, _, hb⟩ := hc; rw [← hb]
  have hpi : 0 < piSide (S := WT) m nT := by
    have := (WT).Lpos
    exact mul_pos (by positivity) (Lattices.sp_pos (k := (WT).k) (WT).Lpos nT)
  -- the cubes `□̃^{R_W+9}` with `S_□ ≠ ∅` meet no cube of `σ₀`
  have hfree : ∀ q : Cube (WT) hM hR, (toDomainsDirichlet (WT) hM hR hD).InD q →
      (ulpSq S mw hmw hC Sb q).Nonempty → ∀ x ∈ enl q (RW + 9), ∀ c0 ∈ paramCubes (S := WT) m nT Yc,
        (WT).ef x ∉ cell (piSide (S := WT) m nT) c0 := by
    intro q hq ⟨c, hc⟩ x hx c0 hc0 hxc0
    have h := hDist c hc.1 q hq RW le_rfl ⟨x, hx, c0, hc0, hxc0⟩ (cm c) (tcube_mono _ q.1 _ (Nat.zero_le _) hc.2)
    rw [(WT).dF_self] at h
    linarith
  -- the sets `J`, `J'` and part (i) with `Y = Y_c`
  set J : Set I := {ι | meetCells (S := WT) m nT Yc (ω ι) = ∅} with hJdef
  set J' : Set I' := {κ | meetCells (S := WT) m nT Yc (ω' κ) = ∅} with hJ'def
  have hinY : ∀ {I₀ : Type} (ω₀ : I₀ → RWalk hD RW) ι, meetCells (S := WT) m nT Yc (ω₀ ι) = ∅ →
      (ω₀ ι).X ⊆ (WT).ef ⁻¹' Yc := fun ω₀ ι h x hx => by
    obtain ⟨c0, hc0L, hxc0⟩ := cells_cover hpi ((WT).ef x)
    by_contra hxY
    have hmem : c0 ∈ meetCells (S := WT) m nT Yc (ω₀ ι) :=
      ⟨⟨hc0L, fun hsub => hxY (hsub hxc0)⟩, x, hx, hxc0⟩
    rw [h] at hmem
    exact hmem
  have hY : ∀ q : Cube (WT) hM hR, (toDomainsDirichlet (WT) hM hR hD).InD q → (q.1 : ℕ) = n →
      (ulpSq S mw hmw hC Sb q).Nonempty → enl q (RW + 9) ⊆ (WT).ef ⁻¹' Yc := fun q hq _ hne x hx => by
    obtain ⟨c0, hc0L, hxc0⟩ := cells_cover hpi ((WT).ef x)
    by_contra hxY
    exact hfree q hq hne x hx c0 ⟨hc0L, fun hsub => hxY (hsub hxc0)⟩ hxc0
  have hIq : ∀ q : Cube (WT) hM hR, (toDomainsDirichlet (WT) hM hR hD).InD q → (q.1 : ℕ) = n →
      (ulpSq S mw hmw hC Sb q).Nonempty → ∀ ι, (ω ι).X ⊆ enl q (RW - 20 * (WT).L) → ι ∈ J := by
    intro q hq _ hne ι hX
    show meetCells (S := WT) m nT Yc (ω ι) = ∅
    refine Set.eq_empty_iff_forall_notMem.2 fun c0 ⟨hc0, x, hx, hxc0⟩ => ?_
    exact hfree q hq hne x (tcube_mono _ q.1 _ (by omega) (hX hx)) c0 hc0 hxc0
  have hΦY : Admissible hD RW 𝔔X ((WT).ef ⁻¹' Yc) Φ := hΦ.mono fun x hx => Or.inl hx
  -- the conditions on `M` of the rates `δ_U/2` and `δ_I`, `r₁(½, ·)` being decreasing
  have hr1 : ((WT).toContSeq).r1 (1 / 2) (δU / 2) ≤ (((WT).R * (WT).L ^ (WT).mM : ℕ) : ℝ) :=
    (r1_anti (WT) (by norm_num) (by positivity) (by linarith)).trans hr3
  have hr2 : ((WT).toContSeq).r1 (1 / 2) δI ≤ (((WT).R * (WT).L ^ (WT).mM : ℕ) : ℝ) :=
    (r1_anti (WT) (by norm_num) (by positivity) (by linarith)).trans hr3
  obtain ⟨-, -, hposJ⟩ := unit_localised_positivity_i S hn mw hmw hC hG hD hR3 hsep 𝔔 𝔔' 𝔔X hX hX' Sb hSb ω b K
    hCU hδU hK hlong hpos ω' b' K' hCIγ hδI hK' hc1 hc2 hc3 hr1 hr2 ((WT).ef ⁻¹' Yc) hY J J'
    (fun ι hι => hinY ω ι hι) (fun κ hκ => hinY ω' κ hκ) hIq Φ hΦY
  -- the operator with parameters
  obtain ⟨Dc, hdec, hent⟩ := ulp_param_ops hsep hX ω b K hCU hδU hK ω' b' K' hCIγ hδI hK' hδIU h4L hMw hnT hmn Yc σ
    s hκ hδM hs hs0 Φ hΦ
  set ε := countND RW * (CU + CIγ) * Real.exp (16 * κp) * Real.exp (-(δI / 2 * D)) with hε
  have hε0 : 0 ≤ ε := by positivity
  set c1 := ((WT).toContSeq).c1 (1 / 2) (δI / 4) with hc1def
  -- the entries of `𝒟` on `S`
  have hentS : ∀ c ∈ Sset, ∀ c' ∈ Sset, ∀ Z, ‖entry Dc c c' Z‖ ≤
      ε * Real.exp (-(δI / 4 * (WT).dF (cm c) (cm c'))) * ‖Z‖ := fun c hc c' hc' Z => by
    have hfar : ∀ {I₀ : Type} (ω₀ : I₀ → RWalk hD RW) ι, (meetCells (S := WT) m nT Yc (ω₀ ι)).Nonempty →
        2 * D ≤ (ω₀ ι).dist (cm c) (cm c') := fun ω₀ ι hne => by
      have h := far_of_dist (ω₀ ι) hne (cm c) (cm c') (A := D) (B := D) fun q' hq' r hr hmeet z hz =>
        ⟨hDist c hc q' hq' r hr hmeet z hz, by rw [(WT).dF_comm]; exact hDist c' hc' q' hq' r hr hmeet z hz⟩
      linarith
    exact hent c c' hD0.le (hfar ω) (hfar ω') Z
  -- the row and column sums
  have hrow : ∀ c ∈ Rf, ∑ c' ∈ Rf, ε * Real.exp (-(δI / 4 * (WT).dF (cm c) (cm c'))) ≤ ε * (4 * c1) :=
    fun c hc => by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hε0
      refine le_trans (Finset.sum_le_sum fun c' _ => Real.exp_le_exp.2 ?_)
        (row_sum_dF Sset n hRn hRM (by positivity) hr3 c (Finset.mem_filter.1 hc).2)
      have := (WT).dF_nonneg (cm c) (cm c')
      nlinarith
  have hcol : ∀ c' ∈ Rf, ∑ c ∈ Rf, ε * Real.exp (-(δI / 4 * (WT).dF (cm c) (cm c'))) ≤ ε * (4 * c1) :=
    fun c' hc' => (le_of_eq (Finset.sum_congr rfl fun c _ => by rw [(WT).dF_comm])).trans (hrow c' hc')
  have hμR : ∀ μ : LBond (WT) → Mat, (∀ c, c ∉ Sset → μ c = 0) → ∀ c ∉ Rf, μ c = 0 := fun μ hμ c hc =>
    hμ c fun h => hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have himage : ∀ μ : LBond (WT) → Mat, (∀ c, c ∉ Sset → μ c = 0) → ∀ c,
      (opParam (S := WT) m nT Yc ω K s Φ μ + opParam (S := WT) m nT Yc ω' K' s Φ μ -
        ((∑' ι : J, K ι.1 Φ) + ∑' κ : J', K' κ.1 Φ) μ) c = ∑ c' ∈ Rf, entryL Dc c c' (μ c') := fun μ hμ c => by
    rw [hdec μ, add_sub_cancel_left, apply_eq_sum_entry_supp Dc Rf μ (hμR μ hμ) c]
    simp only [entryL_apply]
  -- the norm of the difference
  have hdiffpair : ∀ μ : LBond (WT) → Mat, (∀ c, c ∉ Sset → μ c = 0) →
      ‖∑ c ∈ Rf, ∑ c' ∈ Rf, ntr ((μ c)ᴴ * entryL Dc c c' (μ c'))‖ ≤ γf / 8 * ∑ c, hs2 (μ c) := fun μ hμ => by
    have h := kernel_pair_le Rf (fun c c' Z => entryL Dc c c' Z)
      (fun c c' => ε * Real.exp (-(δI / 4 * (WT).dF (cm c) (cm c')))) (fun c c' => by positivity)
      (fun c hc c' hc' Z => by
        rw [entryL_apply]
        exact hentS c (Finset.mem_filter.1 hc).2 c' (Finset.mem_filter.1 hc').2 Z) hrow hcol μ
    rw [sum_hs2_filter Sset μ hμ]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun c _ => hs2_nonneg _))
    have e : Real.sqrt N * (ε * (4 * c1)) = (32 * Real.sqrt N * countND RW * (CU + CIγ) * c1 *
        Real.exp (16 * κp) * Real.exp (-(δI / 2 * D))) / 8 := by rw [hε]; ring
    rw [e]
    linarith only [hc4]
  -- the positivity with `γ_f/4`
  have hpos4 : ∀ μ : LBond (WT) → Mat, (∀ c, μ c ∈ G.lieC) → (∀ c, c ∉ Sset → μ c = 0) →
      1 / 4 * γf * ∑ c, hs2 (μ c) ≤ (∑ c ∈ Rf, ntr ((μ c)ᴴ *
        (opParam (S := WT) m nT Yc ω K s Φ μ + opParam (S := WT) m nT Yc ω' K' s Φ μ) c)).re := fun μ hμL hμ => by
    have h1 := hposJ μ hμL hμ
    have h2 := hdiffpair μ hμ
    have hsplit : ∑ c ∈ Rf, ntr ((μ c)ᴴ *
        (opParam (S := WT) m nT Yc ω K s Φ μ + opParam (S := WT) m nT Yc ω' K' s Φ μ) c) =
        ∑ c ∈ Rf, ntr ((μ c)ᴴ * (((∑' ι : J, K ι.1 Φ) + ∑' κ : J', K' κ.1 Φ) μ) c) +
          ∑ c ∈ Rf, ∑ c' ∈ Rf, ntr ((μ c)ᴴ * entryL Dc c c' (μ c')) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hdec μ, Pi.add_apply, Matrix.mul_add, ntr_add', apply_eq_sum_entry_supp Dc Rf μ (hμR μ hμ) c,
        Matrix.mul_sum, ntr_sum]
      simp only [entryL_apply]
      rfl
    rw [hsplit, Complex.add_re]
    have h3 := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans h2)
    have hS0 : 0 ≤ ∑ c, hs2 (μ c) := Finset.sum_nonneg fun c _ => hs2_nonneg _
    linarith
  refine ⟨hpos4, fun μ hμ => ?_, fun V hV A hA => ?_⟩
  · -- `eq:localised-difference`
    have h := kernel_image_le Rf Rf (fun c c' Z => entryL Dc c c' Z)
      (fun c c' => ε * Real.exp (-(δI / 4 * (WT).dF (cm c) (cm c')))) (fun c c' => by positivity)
      (fun c hc c' hc' Z => by
        rw [entryL_apply]
        exact hentS c (Finset.mem_filter.1 hc).2 c' (Finset.mem_filter.1 hc').2 Z) hrow hcol μ
    rw [Finset.sum_congr rfl fun c _ => congrArg hs2 (himage μ hμ c), sum_hs2_filter Sset μ hμ]
    refine h.trans (le_of_eq ?_)
    rw [hε]
    have hN : Real.sqrt (N : ℝ) ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
    linear_combination (-16 * c1 ^ 2 * (countND RW * (CU + CIγ) * Real.exp (16 * κp) *
      Real.exp (-(δI / 2 * D))) ^ 2 * ∑ c' ∈ Rf, hs2 (μ c')) * hN
  · -- the inverse
    have h := ulp_inverse_of_pos Sset (fun μ => opParam (S := WT) m nT Yc ω K s Φ μ +
      opParam (S := WT) m nT Yc ω' K' s Φ μ) (a := γf / 4) (by positivity)
      (fun μ hμL hμ => by have := hpos4 μ hμL hμ; linarith) V hV A hA
    exact h

/-- **The inverse of `lem:unit-localised-positivity`(i)**: the operator `Γ_{J,K'}` is invertible on the functions on
`S` with values in `𝔤^c`, with an inverse of a norm `‖·‖₂` of at most `4γ_f⁻¹`. -/
theorem unit_localised_positivity_i_inverse (hG : G.LieInput) {hM : 12 ≤ (WT).L ^ (WT).mM} {hR : 12 * (WT).L ≤ (WT).R}
    {ΩD : Set (Tor (ellT (WT).L (WT).mT))} (hD : GridDirichlet (WT) hM hR ΩD) [Fact (S.IsWide ΩD)] (hR3 : 3 ≤ S.R) {RW : ℕ}
    (hsep : 27 * ((20 + 2 * RW) * (WT).L) ≤ (WT).R)
    (𝔔 𝔔' 𝔔X : DomFamily (S := WT) (hM := hM) (hR := hR) (N := N))
    (hX : ∀ q r, 𝔔X q r ⊆ 𝔔 q r) (hX' : ∀ q r, 𝔔X q r ⊆ 𝔔' q r)
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (hSb : Sb ⊆ bStarO S n)
    {I : Type} (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad (WT) N → (LBond (WT) → Mat) →L[ℂ] (LBond (WT) → Mat))
    {CU δU : ℝ} (hCU : 0 ≤ CU) (hδU : 0 < δU) (hK : IsWalkFamily G (dataKind (WT)) (dataKind (WT)) 𝔔 CU 0 δU ω b K)
    (hlong : ∀ q : Cube (WT) hM hR, (toDomainsDirichlet (WT) hM hR hD).InD q → (q.1 : ℕ) = n →
      ∀ ι, ¬ (ω ι).X ⊆ enl q (RW - 20 * (WT).L) → ∀ Φ, Admissible hD RW 𝔔 (ω ι).X Φ →
        ∀ c ∈ ulpSq S mw hmw hC Sb q, ∀ c' ∈ ulpSq S mw hmw hC Sb q, ∀ Z, ‖entry (K ι Φ) c c' Z‖ ≤ b ι * Real.exp (-(11 * δU * ((WT).L : ℝ) ^ (WT).mM)) *
            Real.exp (-(δU / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖)
    {γf : ℝ} (hγf : 0 < γf)
    (hpos : ∀ q : Cube (WT) hM hR, (toDomainsDirichlet (WT) hM hR hD).InD q → (q.1 : ℕ) = n →
      ∀ Φ, Admissible hD RW 𝔔' (enl q (RW + 9)) Φ →
      ∀ ν : LBond (WT) → Mat, (∀ c, ν c ∈ G.lieC) → (∀ c, c ∉ ulpSq S mw hmw hC Sb q → ν c = 0) →
        3 / 4 * γf * ∑ c, hs2 (ν c) ≤ (∑ c ∈ Finset.univ.filter (· ∈ ulpSq S mw hmw hC Sb q),
          ntr ((ν c)ᴴ * ((restrBonds (ulpSq S mw hmw hC Sb q)).comp ((((0 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond (WT) → Mat) +
            ∑' ι : {ι : I | (ω ι).X ⊆ enl q (RW - 20 * (WT).L)}, K ι.1 Φ).comp
              (restrBonds (ulpSq S mw hmw hC Sb q)))) ν c)).re)
    {I' : Type} (ω' : I' → RWalk hD RW) (b' : I' → ℝ)
    (K' : I' → Quad (WT) N → (LBond (WT) → Mat) →L[ℂ] (LBond (WT) → Mat))
    {CIγ δI : ℝ} (hCIγ : 0 ≤ CIγ) (hδI : 0 < δI)
    (hK' : IsWalkFamily G (dataKind (WT)) (dataKind (WT)) 𝔔X CIγ 0 δI ω' b' K')
    (hc1 : 4 * Real.sqrt N * countND RW * CU * ((WT).toContSeq).c1 (1 / 2) (δU / 2) *
      Real.exp (-(11 * δU * ((WT).L : ℝ) ^ (WT).mM)) ≤ γf / 8)
    (hc2 : 96 * Real.sqrt N * countND RW ^ 2 * (Cpu (WT).L * ((WT).L : ℝ) ^ 2 * (WT).L) ^ 2 * CU *
      ((WT).toContSeq).c1 (1 / 2) (δU / 2) ≤ γf * δU ^ 2 * (((WT).L : ℝ) ^ (WT).mM) ^ 2)
    (hc3 : 32 * Real.sqrt N * countND RW * CIγ * ((WT).toContSeq).c1 (1 / 2) δI ≤ γf)
    (hr1 : ((WT).toContSeq).r1 (1 / 2) (δU / 2) ≤ (((WT).R * (WT).L ^ (WT).mM : ℕ) : ℝ))
    (hr2 : ((WT).toContSeq).r1 (1 / 2) δI ≤ (((WT).R * (WT).L ^ (WT).mM : ℕ) : ℝ))
    (Y : Set (Site (SequenceAverages.N0 (WT))))
    (hY : ∀ q : Cube (WT) hM hR, (toDomainsDirichlet (WT) hM hR hD).InD q → (q.1 : ℕ) = n →
      (ulpSq S mw hmw hC Sb q).Nonempty → enl q (RW + 9) ⊆ Y)
    (J : Set I) (J' : Set I') (hJ : ∀ ι ∈ J, (ω ι).X ⊆ Y) (hJ' : ∀ κ ∈ J', (ω' κ).X ⊆ Y)
    (hIq : ∀ q : Cube (WT) hM hR, (toDomainsDirichlet (WT) hM hR hD).InD q → (q.1 : ℕ) = n →
      (ulpSq S mw hmw hC Sb q).Nonempty → ∀ ι, (ω ι).X ⊆ enl q (RW - 20 * (WT).L) → ι ∈ J)
    (Φ : Quad (WT) N) (hΦ : Admissible hD RW 𝔔X Y Φ) :
    ∀ V : Submodule ℂ (LBond (WT) → Mat),
      (∀ μ ∈ V, (∀ c, μ c ∈ G.lieC) ∧ ∀ c, c ∉ ulpS S mw hmw hC Sb → μ c = 0) →
      ∀ A : V →ₗ[ℂ] V, (∀ μ : V, ∀ c ∈ ulpS S mw hmw hC Sb, (A μ : LBond (WT) → Mat) c =
        ((∑' ι : J, K ι.1 Φ) + ∑' κ : J', K' κ.1 Φ) μ c) →
      Function.Bijective A ∧ ∀ μ : V, (γf / 4) ^ 2 * ∑ c, hs2 ((μ : LBond (WT) → Mat) c) ≤
        ∑ c, hs2 ((A μ : LBond (WT) → Mat) c) := by
  intro V hV A hA
  obtain ⟨-, -, hposJ⟩ := unit_localised_positivity_i S hn mw hmw hC hG hD hR3 hsep 𝔔 𝔔' 𝔔X hX hX' Sb hSb ω b K
    hCU hδU hK hlong hpos ω' b' K' hCIγ hδI hK' hc1 hc2 hc3 hr1 hr2 Y hY J J' hJ hJ' hIq Φ hΦ
  refine ulp_inverse_of_pos (ulpS S mw hmw hC Sb) (fun μ => ((∑' ι : J, K ι.1 Φ) + ∑' κ : J', K' κ.1 Φ) μ)
    (a := γf / 4) (by positivity) (fun μ hμL hμ => ?_) V hV A hA
  have h := hposJ μ hμL hμ
  have hS0 : 0 ≤ ∑ c, hs2 (μ c) := Finset.sum_nonneg fun c _ => hs2_nonneg _
  have : γf / 4 * ∑ c, hs2 (μ c) ≤ 3 / 8 * γf * ∑ c, hs2 (μ c) := by nlinarith
  exact this.trans h

end Main

end WalkFamilies
end CoreLean

end
