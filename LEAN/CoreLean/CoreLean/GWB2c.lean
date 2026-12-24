module

public import CoreLean.GWB2b
public import CoreLean.WalkVecLocal
public import CoreLean.WalkVecLocalD
public import CoreLean.WalkSmallThm

@[expose] public section

/-! # `lem:g-walks`: the block bound of `gOp` at a configuration small on `□̃⁵`

BALABAN_CORE.tex, proof of `thm:walks` for `G`, the step "the factor `V_□`" (`‖g‖_{∞,Δ(y'')} ≤ 4(1 + C_h)B_sf
a_{j(y'')}e^{-δd(y'', y')}‖J‖_∞`), used in the proof of `lem:g-walks` for the family `𝒢_□`: `g_BB` with the bounds
`eq:vector-local-values` of the local `G_□` at a configuration small on `□̃⁵` (`cube_vec_ops_U`, `cube_vec_grad_U`). The
numbers of those bounds depend on the smallness only through `ε = 18L²(α + α₁)`; since `SmallOn` is monotone in its
parameters (`SmallOn.le_params`), they are taken at `ε = 18L²c` for a fixed `c`.
* `SmallOn.le_params`, `ab_le`, `gwA`, `gwB`, `gOp_BB_small`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SFBox WalkBridge PartitionUnity CompressedInverse
  SequenceOperators BlockCalc

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`SmallOn` is monotone in its parameters.** -/
lemma SmallOn.le_params {G : GaugeGroup N} {S : SeqDom} {j : ℕ} {Q : Set (Site (SequenceAverages.N0 S))}
    {U : Config N (SequenceAverages.N0 S)} {α α₁ α' α₁' : ℝ} (hα : α ≤ α') (hα₁ : α₁ ≤ α₁')
    (h : SmallOn G S j Q U α α₁) : SmallOn G S j Q U α' α₁' := by
  obtain ⟨U0, A'', A, v, hv, hA, hA'', hU, hg, hval, hdiff⟩ := h
  exact ⟨U0, A'', A, v, hv, hA, hA'', hU, hg,
    fun μ x hx hx' => ⟨(hval μ x hx hx').1.trans hα, (hval μ x hx hx').2.trans hα₁⟩,
    fun μ ν x h1 h2 h3 h4 => ⟨(hdiff μ ν x h1 h2 h3 h4).1.trans hα, (hdiff μ ν x h1 h2 h3 h4).2.trans hα₁⟩⟩

lemma ab_le (c X E P : ℝ) (hE : 0 ≤ E) (hP : 0 ≤ P) : c * (X * E * P) ≤ |c * X| * E * P := by
  calc c * (X * E * P) = c * X * (E * P) := by ring
    _ ≤ |c * X| * (E * P) := mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hE hP)
    _ = |c * X| * E * P := by ring

/-- The number `A` of the value bound of the local `G_□` (`cube_vec_ops_U`), in absolute value. -/
def gwA (T : SeqDom) (N : ℕ) (KoW CW' Koₜ Cₜ ε : ℝ) : ℝ :=
  |SequenceAverages.a0 T ^ 2 *
    Cv T (dsf1 T N) (CsV T N (dsf0 T) ε (cDec T N (dsf0 T) ε (etaW T N KoW CW' ε) Cₜ Koₜ (dsf1 T N)))
      (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8)|

/-- The number `B` of the gradient bound of the local `G_□` (`cube_vec_grad_U`), in absolute value. -/
def gwB (T : SeqDom) (N : ℕ) (KoW CW' Koₜ Cₜ ε : ℝ) : ℝ :=
  |SequenceAverages.a0 T *
    Cg T (dsf1 T N) (CsV T N (dsf0 T) ε (cDec T N (dsf0 T) ε (etaW T N KoW CW' ε) Cₜ Koₜ (dsf1 T N)))
      (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) ε|

set_option linter.unusedVariables false in
/-- **The block bound of `gOp` at a configuration small on `□̃⁵`** with links whose inverses at most double norms. -/
theorem gOp_BB_small [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a KoW CW' Koₜ Cₜ KoW₂ CW'₂ Koₜ₂ Cₜ₂ : ℝ, 0 < a ∧
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
        (heM : e + 1 ≤ S.mM) {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q),
        2 ≤ e → S.L = L → m0 ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        ∀ (U : Config N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ 1 / 32 →
          18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ a →
          SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U α α₁ →
          (∀ μ x (Z : Mat), ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖) →
          2 * ((cubeT hM hR hq hme heM).L : ℝ) ≤
            (((cubeT hM hR hq hme heM).R * (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM : ℕ) : ℝ) →
          ∀ (h : Site (SequenceAverages.N0 S) → ℝ) {Ch : ℝ}, 0 ≤ Ch → (∀ x, |h x| ≤ 1) →
          (∀ μ z, |h (z - unit _ μ) - h z| * ((cubeT hM hR hq hme heM).L : ℝ) ^
            ((cubeT hM hR hq hme heM).toDomSeq).sc z ≤ Ch) →
          (∀ x, 3 / 4 * sM S q.1 < dist (S.ef (bc S.toDomSeq x)) (cubeC hM hR (q := q)) →
            h x = 0 ∧ ∀ μ, h (x - unit _ μ) = 0) →
          let T := cubeT hM hR hq hme heM
          let ε := 18 * (S.L : ℝ) ^ 2 * (α + α₁)
          let A := gwA T N KoW CW' Koₜ Cₜ ε
          let B := gwB T N KoW₂ CW'₂ Koₜ₂ Cₜ₂ ε
          let κ := 7 / 8 * dsf1 T N
          BB (aB S) (dB S) (gOp hM hR hq hme heM hG U h) (nrmB1 S) (nrmB S)
            (Finset.univ.filter fun y : Bp S => dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ 3 / 4 * sM S q.1)
            Finset.univ
            (4 * (4 * (2 * (SequenceAverages.a0 S * Real.sqrt N * B * Real.exp (2 * κ) * 2) * T.L *
                Real.exp (Real.log T.L / (((T.R * T.L ^ T.mM : ℕ)) : ℝ) + κ) +
              Ch * (Real.sqrt N * A * Real.exp (2 * κ) * 2)) * Real.exp (2 * κ))) 1 κ := by
  obtain ⟨m0, hm0, a, KoW, CW', Koₜ, Cₜ, ha, hops⟩ := cube_vec_ops_U G hGc hG hN hconn L hL
  obtain ⟨m1, hm1, a1, KoW₂, CW'₂, Koₜ₂, Cₜ₂, ha1, hgrd⟩ := cube_vec_grad_U G hGc hG hN hconn L hL
  refine ⟨max m0 m1, le_trans hm0 (le_max_left _ _), min a a1, KoW, CW', Koₜ, Cₜ, KoW₂, CW'₂, Koₜ₂, Cₜ₂,
    lt_min ha ha1, ?_⟩
  intro S hM hR e m' hme heM q hq he hSL hm hRe U α α₁ hα hα₁ hsum hsa hS hU hRMT h Ch hCh hh hmC hfar
  intro T ε A B κ
  have hκ : 0 ≤ κ := mul_nonneg (by norm_num) (dsf1_pos T N).le
  refine g_BB hM hR hq hme heM hG U h (abs_nonneg _) (abs_nonneg _) hκ hCh hh hmC hU hRMT hfar ?_ ?_
  · intro y y' z hy hy' hz J F hF hJ hJF
    refine (hops S hM hR (r := 0) hme heM hq (by norm_num) he hSL (le_trans (le_max_left _ _) hm) hRe U α α₁
      hα hα₁ hsum (hsa.trans (min_le_left _ _)) hS hy hy' hz hF hJ hJF).trans ?_
    exact ab_le _ _ _ _ (Real.exp_pos _).le (by positivity)
  · intro y y' z hy hy' hz J F hF hJ hJF ν
    refine (hgrd S hM hR (r := 0) hme heM hq (by norm_num) he hSL (le_trans (le_max_right _ _) hm) hRe U α α₁
      hα hα₁ hsum (hsa.trans (min_le_right _ _)) hS hy hy' hz hF hJ hJF ν).trans ?_
    exact ab_le _ _ _ _ (Real.exp_pos _).le (by positivity)

end WalkLocal
end CoreLean

end
