module

public import CoreLean.WalkEnds0
public import CoreLean.DetEntry

@[expose] public section

/-!
# `lem:determinant-polymers`: `l_b` is holomorphic in the parameters

At a quadruple admissible on `Y⁻` for a set `Y ⊇ Y(σ)`, the function `t ↦ l_b(t1_σ)` is holomorphic on the open
polydisc `|t| < e^{κ₁'}` (`fbS_analyticAt`): each term `s_ι(t)K_ι(Φ)f` is a polynomial in `t` times a fixed object,
and the terms are bounded on a ball about each point of the polydisc by `Mb_ι`, uniformly (`cterm_norm_le`), so that
the series is holomorphic (`analyticAt_tsum`); `l_b` is a finite sum of linear functions of the series.
-/

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity ParamWalks JacReal JacZ ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "E" => (SequenceIndex.LBond S → Mat)

variable {m n : ℕ} (hmn : m + n ≤ S.mT + S.k)

omit [NeZero N] in
/-- The parameter of a cell is a coordinate of `t` or `0`, hence analytic. -/
lemma extP_analytic (b : SequenceIndex.LBond S) (σ : Finset (Pb hmn b)) (c : Torus) :
    AnalyticOnNhd ℂ (fun t : Pb hmn b → ℂ => extP hmn b (restrP σ t) c) Set.univ := by
  intro t₀ _
  unfold extP restrP
  by_cases h : c ∈ sig0 hmn b
  · by_cases h' : (⟨c, h⟩ : Pb hmn b) ∈ σ
    · simp only [h, h', ↓reduceDIte, ↓reduceIte]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Pb hmn b => ℂ) ⟨c, h⟩).analyticAt t₀
    · simp only [h, h', ↓reduceDIte, ↓reduceIte]
      exact analyticAt_const
  · simp only [h, ↓reduceDIte]
    exact analyticAt_const

omit [NeZero N] in
lemma coef_analytic (b : SequenceIndex.LBond S) (σ : Finset (Pb hmn b)) (ω₀ : RWalk hD RW) :
    AnalyticOnNhd ℂ (fun t : Pb hmn b → ℂ =>
      cellParam (cellsP hmn (cell (piSide (S := S) m n) (kb m n b))) (extP hmn b (restrP σ t)) ω₀) Set.univ :=
  fun t₀ ht₀ => Finset.analyticAt_fun_prod _ fun c _ => extP_analytic hmn b σ c t₀ ht₀

/-- **`t ↦ 𝓛_b(t1_σ)f` is holomorphic** on the open polydisc `|t| < e^{κ₁'}`. -/
theorem Lfun_analyticAtW (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m)
    (hn : S.Ω (n + 1) = ∅) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E} (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K)
    (hδ : 0 < δ) (b : SequenceIndex.LBond S) (σ : Finset (Pb hmn b)) {κp : ℝ} (hκ : 0 ≤ κp)
    (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m) {Y : Set Torus} (hY : Ysig hmn b σ ⊆ Y) {W : Set Fine}
    (hW : ∀ ω₁ : RWalk hD RW, Xplus n ω₁ ⊆ Y → ω₁.X ⊆ W) {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 W Φ) (f : E)
    {t₀ : Pb hmn b → ℂ}
    (ht₀ : ∀ i, ‖t₀ i‖ < Real.exp κp) :
    AnalyticAt ℂ (fun t => Lfun hmn ω K b (extP hmn b (restrP σ t)) Φ f) t₀ := by
  have dk := dataKind_isBlockNorm (N := N) S hRM
  have dks := dataKind_isSeminormKind (N := N) (S := S)
  -- a ball about `t₀` in the polydisc
  have hopen : IsOpen {t : Pb hmn b → ℂ | ∀ i, ‖t i‖ < Real.exp κp} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt ((continuous_apply i).norm) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen t₀ ht₀
  obtain ⟨Cd, hCd⟩ := dks.dom
  set M : I → ℝ := fun ι => max Cd 0 * (Real.exp (16 * κp) * (∑ y : Bp S, vectorBlockSpacing S y.1 ^ (0 : ℤ)) *
    ∑ y' : Bp S, (dataKind (N := N) S).blk Φ.U f y') * bn ι
  refine AnalyticSeries.analyticAt_tsum (M := M) hε (fun ι => ?_) (fun ι t ht => ?_)
    ((b_summable' hK).mul_left _)
  · intro t _
    exact (coef_analytic hmn b σ (ω ι) t (Set.mem_univ _)).smul analyticAt_const
  · have hle : ∀ i, ‖t i‖ ≤ Real.exp κp := fun i => (hball ht i).le
    have hpw : ∀ ι' y y', ‖cellParam (cellsP hmn (cell (piSide (S := S) m n) (kb m n b)))
        (extP hmn b (restrP σ t)) (ω ι')‖ ≤ Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι').dist y y') :=
      fun ι' y y' => coef_bound hmn h4L hMw hn b σ t hκ hδ hδM hle (ω ι') y y'
    exact cterm_norm_le hK dk dk hδ hpw (fun h => hΦ.mono (X_sub_Ysig_W hmn b σ t (ω ι) h hY hW)) f (hCd Φ.U)

/-- **`t ↦ l_b(t1_σ)` is holomorphic** on the open polydisc `|t| < e^{κ₁'}`. -/
theorem fbS_analyticAtW (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m)
    (hn : S.Ω (n + 1) = ∅) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E} (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K)
    (hδ : 0 < δ) (b : SequenceIndex.LBond S) (σ : Finset (Pb hmn b)) {κp : ℝ} (hκ : 0 ≤ κp)
    (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m) {Y : Set Torus} (hY : Ysig hmn b σ ⊆ Y) {W : Set Fine}
    (hW : ∀ ω₁ : RWalk hD RW, Xplus n ω₁ ⊆ Y → ω₁.X ⊆ W) {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 W Φ)
    {t₀ : Pb hmn b → ℂ}
    (ht₀ : ∀ i, ‖t₀ i‖ < Real.exp κp) :
    AnalyticAt ℂ (fbS hG hmn ω K b σ Φ) t₀ := by
  unfold fbS lb
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have h := Lfun_analyticAtW hmn h4L hMw hn hRM hK hδ b σ hκ hδM hY hW hΦ
    (Pi.single (M := fun _ => Mat) b ((basisC hG i : VC hG) : Mat)) ht₀
  have hlin : (fun Z : E => (basisC hG).coord i (projC hG (Z b))) =
      ((basisC hG).coord i).toContinuousLinearMap.comp ((projC hG).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : SequenceIndex.LBond S => Mat) b)) := by
    funext Z; rfl
  have hA : AnalyticAt ℂ (fun Z : E => (basisC hG).coord i (projC hG (Z b)))
      (Lfun hmn ω K b (extP hmn b (restrP σ t₀)) Φ (Pi.single (M := fun _ => Mat) b ((basisC hG i : VC hG) : Mat))) := by
    rw [hlin]; exact ContinuousLinearMap.analyticAt _ _
  exact AnalyticAt.comp (g := fun Z : E => (basisC hG).coord i (projC hG (Z b)))
    (f := fun t => Lfun hmn ω K b (extP hmn b (restrP σ t)) Φ
      (Pi.single (M := fun _ => Mat) b ((basisC hG i : VC hG) : Mat))) hA h

/-- **`t ↦ 𝓛_b(t1_σ)f` is holomorphic** on the open polydisc `|t| < e^{κ₁'}`, at a quadruple admissible on `Y⁻`. -/
theorem Lfun_analyticAt (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m)
    (hn : S.Ω (n + 1) = ∅) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E} (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K)
    (hδ : 0 < δ) (b : SequenceIndex.LBond S) (σ : Finset (Pb hmn b)) {κp : ℝ} (hκ : 0 ≤ κp)
    (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m) {Y : Set Torus} (hY : Ysig hmn b σ ⊆ Y) {Φ : Quad S N}
    (hΦ : Admissible hD RW 𝔔 (Yminus (S := S) (S.ef ⁻¹' Y)) Φ) (f : E) {t₀ : Pb hmn b → ℂ}
    (ht₀ : ∀ i, ‖t₀ i‖ < Real.exp κp) :
    AnalyticAt ℂ (fun t => Lfun hmn ω K b (extP hmn b (restrP σ t)) Φ f) t₀ :=
  Lfun_analyticAtW hmn h4L hMw hn hRM hK hδ b σ hκ hδM hY (fun _ h => X_sub_Yminus h) hΦ f ht₀

/-- **`t ↦ l_b(t1_σ)` is holomorphic** on the open polydisc `|t| < e^{κ₁'}`, at a quadruple admissible on `Y⁻`. -/
theorem fbS_analyticAt (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m)
    (hn : S.Ω (n + 1) = ∅) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E} (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K)
    (hδ : 0 < δ) (b : SequenceIndex.LBond S) (σ : Finset (Pb hmn b)) {κp : ℝ} (hκ : 0 ≤ κp)
    (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m) {Y : Set Torus} (hY : Ysig hmn b σ ⊆ Y) {Φ : Quad S N}
    (hΦ : Admissible hD RW 𝔔 (Yminus (S := S) (S.ef ⁻¹' Y)) Φ) {t₀ : Pb hmn b → ℂ}
    (ht₀ : ∀ i, ‖t₀ i‖ < Real.exp κp) :
    AnalyticAt ℂ (fbS hG hmn ω K b σ Φ) t₀ :=
  fbS_analyticAtW hG hmn h4L hMw hn hRM hK hδ b σ hκ hδM hY (fun _ h => X_sub_Yminus h) hΦ ht₀

end WalkFamilies

end CoreLean
