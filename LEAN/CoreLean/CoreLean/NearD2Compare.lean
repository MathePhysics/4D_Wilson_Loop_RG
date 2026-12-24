module

public import CoreLean.NearDataMapDecomp
public import CoreLean.NearChainTwo
public import CoreLean.NC3

@[expose] public section

/-! # The second derivative of the near function through the data map

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the comparison": "Differentiating twice at `0`,
with `D𝐄̃_{X,z}(0) = 0` by (a) …, `D²(𝐄̃ ∘ 𝓑)(0)[B₁, B₂] − D²𝐄̃(0)[B₁, B₂] = D²𝐄̃(0)[𝓑'_SB₁, B₂] + D²𝐄̃(0)[B₁, 𝓑'_SB₂] +
D²𝐄̃(0)[𝓑'_SB₁, 𝓑'_SB₂]`."

For a function `Φ` of the data of `□₀`, holomorphic near `0`, with `DΦ(0) = 0` and `D²Φ(0)[dλ, ·] = 0` (the conclusions of
`nf_ward`), and a function `F` of the data of `𝕋` with `F = Φ ∘ Ψ` near `0`, `Ψ = P ∘ 𝓑`: by the chain rule of the
second order (`iteratedFDeriv_two_comp_analytic`), `D²F(0)[v, w] = D²Φ(0)[Ψ'(0)v, Ψ'(0)w]`; and
`Ψ'(0)v = ιv + dλ_v + S_v`, the gradients dropping out by the Ward identity and the symmetry of `D²Φ(0)`
(`iteratedFDeriv_perm`, `D2_strip`): `D²F(0)[v, w] = D²Φ(0)[ιv + S_v, ιw + S_w]` (`D2_compare`).
* `D2_compare`. -/

open Set Metric Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages BlockFormDirichlet WalkLocal StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`D²F(0)[v, w] = D²Φ(0)[ιv + S_v, ιw + S_w]`** (see the module documentation). -/
theorem D2_compare (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb)
    {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) (hj : j ≤ S.k)
    (c_u : ZoneChart S Q univ j hj)
    (Φ : (LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG) → ℂ)
    (F : (LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) → ℂ) {ρΦ : ℝ} (hρΦ : 0 < ρΦ)
    (hΦan : ∀ B, ‖B‖ < ρΦ → AnalyticAt ℂ Φ B) (hd1 : fderiv ℂ Φ 0 = 0)
    (hward : ∀ (lam : Site (SequenceAverages.N0 (zoneT S Q (cube0 S n k) j hj)) → G.lieCSubmodule hG)
      (B₁ : LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG),
      iteratedFDeriv ℂ 2 Φ 0 ![dlS (zoneT S Q (cube0 S n k) j hj) lam, B₁] = 0)
    (heq : (fun B => Φ (projL hG (calB (k := k) c_u B))) =ᶠ[𝓝 0] F)
    (v w : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :
    iteratedFDeriv ℂ 2 F 0 ![v, w] =
      fderiv ℂ (fderiv ℂ Φ) 0 (iotaD (k := k) v + remD (k := k) c_u v) (iotaD (k := k) w + remD (k := k) c_u w) := by
  classical
  obtain ⟨ρ, M, hρ, hM0, hCB⟩ := calB_facts G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨-, hBf⟩ := hCB S Q hSL hSame hϱ hM hβd hn k hj1 hjn hj c_u
  set Ψ : (LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) → (LBond (zoneT S Q (cube0 S n k) j hj) →
    G.lieCSubmodule hG) := fun B => projL hG (calB (k := k) c_u B) with hΨ
  have hΨ0 : Ψ 0 = 0 := by rw [hΨ]; simp only [calB_zero, map_zero]
  -- `Ψ` is holomorphic near `0`, `Φ` near `Ψ(0) = 0`
  have hΨan : ∀ᶠ B in 𝓝 0, AnalyticAt ℂ Ψ B := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with B hB
    exact AnalyticAt.comp (g := ⇑(projL (ι := LBond (zoneT S Q (cube0 S n k) j hj)) hG))
      (f := calB (k := k) c_u) ((projL (ι := LBond (zoneT S Q (cube0 S n k) j hj)) hG).analyticAt _)
      (hBf B (mem_ball_zero_iff.1 hB)).1
  have hΦan' : ∀ᶠ y in 𝓝 (Ψ 0), AnalyticAt ℂ Φ y := by
    rw [hΨ0]
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρΦ)] with y hy
    exact hΦan y (mem_ball_zero_iff.1 hy)
  -- the chain rule
  have hchain := iteratedFDeriv_two_comp_analytic hΦan' hΨan v w
  rw [hΨ0, hd1, zero_apply, add_zero] at hchain
  have hF : iteratedFDeriv ℂ 2 F 0 = iteratedFDeriv ℂ 2 (Φ ∘ Ψ) 0 :=
    ((heq.symm).iteratedFDeriv ℂ 2).eq_of_nhds
  rw [hF, hchain, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  -- `Ψ'(0)v = ιv + dλ_v + S_v`
  have hdec : ∀ u : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, fderiv ℂ Ψ 0 u =
      iotaD (k := k) u + dlS (zoneT S Q (cube0 S n k) j hj) (fun x => lamD (S := S) c_u u x) + remD (k := k) c_u u := by
    intro u
    unfold remD
    abel
  rw [hdec v, hdec w]
  -- the Ward identity and the symmetry
  have hg : ∀ (lam : Site (SequenceAverages.N0 (zoneT S Q (cube0 S n k) j hj)) → G.lieCSubmodule hG) y,
      fderiv ℂ (fderiv ℂ Φ) 0 (dlS (zoneT S Q (cube0 S n k) j hj) lam) y = 0 := fun lam y => by
    have h := hward lam y
    rw [iteratedFDeriv_two_apply] at h
    simpa using h
  have hsym : ∀ x y, fderiv ℂ (fderiv ℂ Φ) 0 x y = fderiv ℂ (fderiv ℂ Φ) 0 y x := fun x y => by
    have h := RetainedNear.iteratedFDeriv_perm (f := Φ) (isOpen_ball (x := 0) (ε := ρΦ))
      (fun B hB => hΦan B (mem_ball_zero_iff.1 hB)) (mem_ball_self hρΦ) ![x, y] (Equiv.swap 0 1)
    have e : (![x, y] ∘ Equiv.swap 0 1 : Fin 2 → _) = ![y, x] := by funext i; fin_cases i <;> rfl
    rw [e, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply] at h
    simpa using h.symm
  exact D2_strip _ (hg _) (hg _) hsym
