module

public import CoreLean.PairDirichletVectorGradient
public import CoreLean.PropagatorsCorVectorPlainWeighted

@[expose] public section

/-! The supported first-order Green correction in the weighted field norm. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages SequenceOperators VecUnits
open PairConcrete SequenceSymmetry
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a₀" => SequenceAverages.a0 S
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" y "]" => (a₀ * aB S y)
local notation "weight[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1
local notation "Green[" hG "," V "," ΩD "]" =>
  GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD) (PairConcrete.aC_ne S)

/-- Coefficient of the current bound in the supported first-order
correction. This uses the larger of the value and signed-gradient
bounds for the covariant scalar gradient. -/
def dirichletFirstOrderCoefficient (S : SeqDom) (ρ α C B₀ Bβ B'₀ c : ℝ) : ℝ :=
  let B := (S.L : ℝ) ^ (4 : ℝ) * B₀ * c
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let D := 4 * C * (S.L : ℝ)^2 * Real.exp ((2 * ε + ρ) * (S.L + 4))
  let F := 1 + B * (1 + B) * D
  let K := 24 * F
  let Z := (2 ^ 15 * (S.L : ℝ)^2)
  let Bcut := (1 + C * Z) * (S.L : ℝ)^2 + 1 * C^2 * (S.L : ℝ)^3
  let H := (S.L : ℝ) ^ (4 : ℝ) * (Bβ * (1 + Z)) * c
  let Kψ := (1 + 12 * (S.L : ℝ) * α) *
    (Real.exp (ρ * (8 * S.L + 2)) * Bcut * (B * K + B^2 * (K + K)) + H * K)
  let Kv := (S.L : ℝ) ^ (4 : ℝ) * (768 * Bβ * (1 + Z)) * c
  let Kd := (S.L : ℝ) ^ (4 : ℝ) * (2 * B'₀) * c
  (B * (6 * F) + max Kv Kd * Kψ) / 2

theorem dirichletFirstOrderCoefficient_nonneg (S : SeqDom) {ρ α C B₀ Bβ B'₀ c : ℝ}
    (hα : 0 ≤ α) (hC : 0 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀) (hc : 0 ≤ c) :
    0 ≤ dirichletFirstOrderCoefficient S ρ α C B₀ Bβ B'₀ c := by
  have hL : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  unfold dirichletFirstOrderCoefficient
  positivity

private theorem weighted_norm_of_twice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u v z : E} (he : (2 : ℂ) • u = v + z) {w A B : ℝ}
    (hw : 0 ≤ w) (hV : w * ‖v‖ ≤ A) (hZ : w * ‖z‖ ≤ B) :
    w * ‖u‖ ≤ (A + B) / 2 := by
  have h : ‖(2 : ℂ) • u‖ ≤ ‖v‖ + ‖z‖ := by rw [he]; exact norm_add_le _ _
  rw [norm_smul, Complex.norm_ofNat] at h
  have hw' := mul_le_mul_of_nonneg_left h hw
  linarith only [hw', hV, hZ]
-- The two parts are evaluated on the same physical Green operator before taking their half-sum.
/-- The actual supported first-order correction, followed by the retained
Green operator, in both pointwise orders used by the contraction. -/
theorem retained_dirichlet_first_order_pointwise {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε B₀ Bβ B'₀ B'β c C M γ α : ℝ}
    (hP : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hUnit : RetainedPropagatorInvertible hG ΩD V)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀)
    (hε : 0 ≤ ε) (hε₀ : ε ≤ β₀) (hε₁ : ε ≤ 1)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U)
    (X : Forms) (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    (A J : Forms) (hM : 0 ≤ M) (hγ : 0 ≤ γ)
    (hV : ∀ i x, V i x ∈ G.complexified)
    (hA : ∀ i x, A i x ∈ G.lieC) (hJ : ∀ i x, J i x ∈ G.lieC) (base : Bp S)
    (hAw : ∀ (p : Bp S) i x, x ∈ block[p] →
      weight[ρ,p,base] * spacing[p] * ‖A i x‖ ≤ M)
    (hForward : ∀ (p : Bp S) i x, x ∈ block[p] →
      weight[ρ,p,base] * ‖Dfw (a₀ : ℂ) V i (A i) x‖ ≤ spacing[p] ^ (-2 : ℤ) * M)
    (hJw : ∀ (p : Bp S) i x, x ∈ block[p] → spacing[p]^3 * ‖J i x‖ ≤ γ)
    (y : Bp S) (x : Fine) (hx : x ∈ block[y]) (i : Fin 4) :
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), V, J, 1, S.ef ⁻¹' ΩD⟩
    let u := Green[hG,V,ΩD] (dirichletDeltaPi S hG d A)
    let K := dirichletFirstOrderCoefficient S ρ α C B₀ Bβ B'₀ c
    weight[ρ,y,base] * ‖u i x‖ ≤ spacing[y] ^ (-1 : ℝ) * (K * γ * M) ∧
      ∀ b κ, weight[ρ,y,base] * ‖vectorSignedDiff b (a₀ : ℂ) V κ u i x‖ ≤
        spacing[y] ^ (-2 : ℝ) * (K * γ * M) := by
  intro d u K
  let l := dirichletGaugeFunction S hG d A
  let ψ := RsD S hG d.inN d.log d.U d.aa d.ΩD
    (Gp S hG d.inN d.log d.U d.aa d.ΩD (currentVertexSource S d A l))
  let m := mVert (a₀ : ℂ) V J l
  let u₀ := Green[hG,V,ΩD] m
  let u₁ := Green[hG,V,ΩD] (D0L (a₀ : ℂ) V ψ)
  let w := weight[ρ,y,base]
  let B := (S.L : ℝ) ^ (4 : ℝ) * B₀ * c
  let Z := (2 ^ 15 * (S.L : ℝ)^2)
  let Bcut := (1 + C * Z) * (S.L : ℝ)^2 + 1 * C^2 * (S.L : ℝ)^3
  let H := (S.L : ℝ) ^ (4 : ℝ) * (Bβ * (1 + Z)) * c
  let EW := Real.exp (ρ * (8 * S.L + 2))
  let Dg := 4 * C * (S.L : ℝ)^2 * Real.exp ((2 * (Real.log S.L / RM) + ρ) * (S.L + 4))
  let F := 1 + B * (1 + B) * Dg
  let K₀ := 24 * F
  let M₀ := 24 * γ * (M + B * (1 + B) * (Dg * M))
  let Mψ := (1 + 12 * (S.L : ℝ) * α) * (EW * Bcut * (B * M₀ + B^2 * (M₀ + M₀)) + H * M₀)
  let Kψ := (1 + 12 * (S.L : ℝ) * α) * (EW * Bcut * (B * K₀ + B^2 * (K₀ + K₀)) + H * K₀)
  let Kv := (S.L : ℝ) ^ (4 : ℝ) * (768 * Bβ * (1 + Z)) * c
  let Kd := (S.L : ℝ) ^ (4 : ℝ) * (2 * B'₀) * c
  let Kg := max Kv Kd
  let Km := B * (6 * F)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum y)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hF : 0 ≤ F := by dsimp only [F, Dg]; positivity
  have hKm : 0 ≤ Km := by dsimp only [Km]; positivity
  have hKψ : 0 ≤ Kψ := by dsimp only [Kψ, K₀, EW, Bcut, H, Z]; positivity
  have hMass : 0 ≤ 6 * F * (γ * M) := by positivity
  have hW : 0 ≤ w := (Real.exp_pos _).le
  have hs : 0 ≤ spacing[y] := (mul_pos (a0_pos S) (aB_pos S y)).le
  have hEqB : (S.L : ℝ) ^ (4 : ℝ) * B₀ * c = B := rfl
  have hM₀ : M₀ = K₀ * (γ * M) := by dsimp only [M₀, K₀, F]; ring
  have hMψ : Mψ = Kψ * (γ * M) := by
    dsimp only [Mψ, Kψ]
    rw [hM₀]
    ring
  have hκ : K = (Km + Kg * Kψ) / 2 := rfl
  have hρ' : ρ ≤ r / 8 := hρr.trans (by linarith)
  have hScale' : 4 * Real.log S.L ≤ (r / 8) * RM := hScale.trans
    (mul_le_mul_of_nonneg_right (by linarith) S.RMS_pos.le)
  have hSum' : (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c := by
    refine (Finset.sum_le_sum fun p _ => ?_).trans (hSum y)
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (dB_nonneg S y p)))
  have hCut := determiningCutoff_holder hRM y hε hε₁
  have hSources := (retained_dirichlet_current_vertex_weighted_bounds hG hP hr hρ hρr hScale hSum
    hRM hTrans hC hB₀ hBβ hε hε₀ hε₁ y base (determiningCutoff y) (by norm_num)
    (by positivity) hCut A J hM hM hγ hV hA hJ hAw hForward hJw).2
  have hMassOrder (p : Bp S) (j : Fin 4) (z : Fine) (hz : z ∈ block[p]) :
      weight[ρ,p,base] * ‖m j z‖ ≤ spacing[p] ^ (-3 : ℝ) * (6 * F * (γ * M)) := by
    have h := hSources p j z hz
    change weight[ρ,p,base] * ‖m j z‖ ≤ spacing[p] ^ (-3 : ℤ) * (6 * γ * (M + B * (1 + B) * (Dg * M))) at h
    refine h.trans_eq ?_
    rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    dsimp only [F]
    ring
  have hm := retained_vector_plain_weighted_pointwise hG hP.vector hρ hρ' hScale'
    (by norm_num : |(-3 : ℝ)| ≤ 4) hB₀ y base x hx hSum' m hMass hMassOrder i
  rw [show (-3 : ℝ) + 2 = -1 by norm_num, show (-3 : ℝ) + 1 = -2 by norm_num, hEqB] at hm
  have hGrad := retained_dirichlet_current_gradient_weighted hG hP hr hρ hρr hScale hSum
    hRM hTrans hC hB₀ hBβ hB'₀ hε hε₀ hε₁ hWide hU X hα hαs hReg hMove
    A J hM hM hγ hV hA hJ base hAw hForward hJw y x hx i
  change w * ‖u₁ i x‖ ≤ Kv * spacing[y] ^ (-1 : ℝ) * Mψ ∧
    (∀ b κ, w * ‖vectorSignedDiff b (a₀ : ℂ) V κ u₁ i x‖ ≤ Kd * spacing[y] ^ (-2 : ℝ) * Mψ) at hGrad
  rw [hMψ] at hGrad
  have hPsiBound : 0 ≤ Kψ * (γ * M) := by positivity
  have hmVal : w * ‖u₀ i x‖ ≤ spacing[y] ^ (-1 : ℝ) * (Km * (γ * M)) :=
    hm.1.trans_eq (by dsimp only [Km]; ring)
  have hmGrad (b : Bool) (κ : Fin 4) :
      w * ‖vectorSignedDiff b (a₀ : ℂ) V κ u₀ i x‖ ≤ spacing[y] ^ (-2 : ℝ) * (Km * (γ * M)) :=
    (hm.2 b κ).trans_eq (by dsimp only [Km]; ring)
  have hgVal : w * ‖u₁ i x‖ ≤ spacing[y] ^ (-1 : ℝ) * (Kg * Kψ * (γ * M)) := by
    refine hGrad.1.trans ?_
    have h := mul_le_mul_of_nonneg_right (le_max_left Kv Kd) (Real.rpow_nonneg hs (-1))
    exact (mul_le_mul_of_nonneg_right h hPsiBound).trans_eq (by ring)
  have hgGrad (b : Bool) (κ : Fin 4) :
      w * ‖vectorSignedDiff b (a₀ : ℂ) V κ u₁ i x‖ ≤ spacing[y] ^ (-2 : ℝ) * (Kg * Kψ * (γ * M)) := by
    refine (hGrad.2 b κ).trans ?_
    have h := mul_le_mul_of_nonneg_right (le_max_right Kv Kd) (Real.rpow_nonneg hs (-2))
    exact (mul_le_mul_of_nonneg_right h hPsiBound).trans_eq (by ring)
  have hSplit : (2 : ℂ) • u = u₀ + u₁ := by
    have h := dirichletDeltaPi_current_vertex S hG d hUnit.1 hUnit.2.1 A
    change (2 : ℂ) • dirichletDeltaPi S hG d A = m + D0L (a₀ : ℂ) V ψ at h
    have he := congrArg (fun f : Forms => Green[hG,V,ΩD] f) h
    simpa only [map_smul, map_add] using he
  constructor
  · have h : (2 : ℂ) • u i x = u₀ i x + u₁ i x :=
      congrArg (fun f : Forms => f i x) hSplit
    exact (weighted_norm_of_twice h hW hmVal hgVal).trans_eq (by rw [hκ]; ring)
  · intro b κ
    have he := congrArg (vectorSignedDiff b (a₀ : ℂ) V κ) hSplit
    rw [map_smul, map_add] at he
    have h : (2 : ℂ) • vectorSignedDiff b (a₀ : ℂ) V κ u i x =
        vectorSignedDiff b (a₀ : ℂ) V κ u₀ i x + vectorSignedDiff b (a₀ : ℂ) V κ u₁ i x :=
      congrArg (fun f : Forms => f i x) he
    exact (weighted_norm_of_twice h hW (hmGrad b κ) (hgGrad b κ)).trans_eq (by rw [hκ]; ring)

end

end CoreLean.WalkLocal
