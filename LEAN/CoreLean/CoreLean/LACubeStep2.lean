module

public import CoreLean.CubeFactor
public import CoreLean.LACubeStep1
public import CoreLean.LACubeW
public import CoreLean.LAChain1
public import CoreLean.LACubeTheta

@[expose] public section

/-! # The gauges and the transformation of corresponding cubes of the step

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the fourth term: in the setting of `cubeStep_h` (a good cube of
the step with `□̂₀ ⊂ Y`, its image cube, the charts, and corresponding pairs), at the fine sites `x` of `□₀`:
* `w''(q')(τx) = w''(q)(x)` (`cubeStep_w''`: `Z = e^{ia₀𝔥}` is carried at the sites of the box of the radius
  `R = 4L^{n+2}` about `x`, which lie in `X̂`, and the radii of the site factors and of the chain fit, `fdRad_le`);
* `u(τx) = u(x)` for the gauge of contours (`cubeStep_u`, `cubeU_map` at the points `x₀ + m` of the box);
* `ĝ(q')(τx) = ĝ(q)(x)` (`cubeStep_ghat`: `ū` at the determining point, a site of `□₀`, `centre_mem_cube0`);
* `w(q')(τx) = w(q)(x)` (`cubeStep_w`);
* `Θ(q')(τx) = Θ(q)(x)` for the gauges `g`, `g'` of the charts (`g.w = c.w`) (`cubeStep_theta`: the chain transport
  by `blockChainTransport_map`, the configurations of the pairs corresponding on `X̂`).
* `fdRad_le`, `cubeR_top`, `cubeR_chain`, `cubeStep_w''`, `cubeStep_u`, `cubeStep_ghat`, `cubeStep_w`,
  `cubeStep_theta`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational RelativeAverage WalkLocal PairConcrete
  BlockFormDirichlet.LayerBump SequenceOperators StepCubes

/-- **The radius of the site factors**: `fdRad_j(R) ≤ (2h + 1)^j(R + 7)` for `h ≥ 1`. -/
lemma fdRad_le (hh : ℕ) (hh1 : 1 ≤ hh) : ∀ j R, fdRad hh j R ≤ (2 * hh + 1) ^ j * (R + 7)
  | 0, R => by simp only [fdRad, pow_zero, one_mul]; omega
  | j + 1, R => by
    show fdRad hh j ((2 * hh + 1) * (R + 1) + 7 * hh + 3) ≤ _
    refine (fdRad_le hh hh1 j _).trans ?_
    rw [pow_succ, mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    have e : (2 * hh + 1) * (R + 7) = (2 * hh + 1) * (R + 1) + 6 * (2 * hh + 1) := by ring
    rw [e]
    omega

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N] {Gg : GaugeGroup N} {hG : Gg.LieInput}

/-- **The radius `R` covers the site factors**: `(2h + 1)^j + fdRad_j(0) ≤ R`, `j ≤ n + 1`. -/
lemma cubeR_top : ∀ j ≤ G.n + 1, (((2 * SequenceAverages.hS G.T + 1) ^ j : ℕ) : ℤ) +
    (fdRad (SequenceAverages.hS G.T) j 0 : ℤ) ≤ (cubeR (SequenceAverages.hS G.T) G.n : ℤ) := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := pow_facts (G := G) hj
  have hf := fdRad_le (SequenceAverages.hS G.T) G.hS_pos j 0
  rw [two_hS_add_one] at hf ⊢
  have hR : cubeR (SequenceAverages.hS G.T) G.n = 4 * G.S.L ^ (G.n + 2) := by
    unfold cubeR; rw [two_hS_add_one]
  have key : G.S.L ^ j + fdRad (SequenceAverages.hS G.T) j 0 ≤ cubeR (SequenceAverages.hS G.T) G.n := by
    rw [hR]; omega
  exact_mod_cast key

/-- **The radius `R` covers the chain**: `(2h + 1)^{j+1} + radL_j(4h + 1) ≤ R`, `j < n + 1`. -/
lemma cubeR_chain : ∀ j < G.n + 1, (((2 * SequenceAverages.hS G.T + 1) ^ (j + 1) : ℕ) : ℤ) +
    (radL (SequenceAverages.hS G.T) j (4 * SequenceAverages.hS G.T + 1) : ℤ) ≤
      (cubeR (SequenceAverages.hS G.T) G.n : ℤ) := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := pow_facts (G := G) (show j + 1 ≤ G.n + 1 by omega)
  have hh1 := G.hS_pos
  have hL := two_hS_add_one (G := G)
  have hr := radL_le (SequenceAverages.hS G.T) hh1 j (4 * SequenceAverages.hS G.T + 1)
  rw [hL] at hr
  rw [hL]
  have hc : 4 * SequenceAverages.hS G.T + 1 + 7 * SequenceAverages.hS G.T + 2 ≤ 6 * G.S.L := by omega
  have hm : G.S.L ^ j * (4 * SequenceAverages.hS G.T + 1 + 7 * SequenceAverages.hS G.T + 2) ≤
      G.S.L ^ j * (6 * G.S.L) := Nat.mul_le_mul_left _ hc
  have e : G.S.L ^ j * (6 * G.S.L) = 6 * G.S.L ^ (j + 1) := by rw [pow_succ]; ring
  have hR : cubeR (SequenceAverages.hS G.T) G.n = 4 * G.S.L ^ (G.n + 2) := by
    unfold cubeR; rw [hL]
  have key : G.S.L ^ (j + 1) + radL (SequenceAverages.hS G.T) j (4 * SequenceAverages.hS G.T + 1) ≤
      cubeR (SequenceAverages.hS G.T) G.n := by
    rw [hR]; omega
  exact_mod_cast key

variable [G.DirFixed]

variable (hmM : G.S'.mM = G.S.mM)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
  (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
  (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k)
  {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) (k : Fin 4 → Fin (stepQ G.S G.n))
  (hsub : hatCells G.S G.n G.mw G.hmw G.hC hab (cube0 G.S G.n k) ⊆ Y)
  (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X)
  (Q : PairSetting hG G.S) (hmcS : Q.mc ≤ G.S'.mT)
  (q : PairOn (N := N) G.S (cube0 G.S G.n k))
  (q' : PairOn (N := N) G.S' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)))
  (hU : ∀ y ∈ G.X, ∀ ν, pairConfig G.S' q' ν (G.τ.map y) = pairConfig G.S q ν y)

include hmM hvd hdN hdN' h10 h10' hab hR hsub hU in
/-- **The gauge of contours is carried at the sites of `□₀`.** -/
theorem cubeStep_u {x : Site (SequenceAverages.N0 G.T)} (hx : G.T.ef x ∈ cube0 G.S G.n k) :
    cubeU G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX) q' (G.τ.map x) = cubeU G.S G.n k q x := by
  have hd := deep_of_F3 hab hR k hsub
  obtain ⟨hcX, hcorner⟩ := cubeCorner_map hmM hvd hdN hdN' h10 h10' k hd hkX
  obtain ⟨m, hm, rfl⟩ := cube0_hcube h10 k x hx
  exact G.cubeU_map q q' hcX hcorner (cube_hLL hmM) (cube0_boxK h10 k hd) (cube_hK h10) (cube_hK' h10' hmM)
    (by omega) hU m (fun ν => by have := hm ν; omega)

include hmM hvd hdN hdN' h10 h10' hab hR hsub hU in
/-- **`ĝ = ūu⁻¹` is carried at the sites of `□₀`.** -/
theorem cubeStep_ghat (U : SupportedConfig G.S (fineSet G.S (cube0 G.S G.n k)) N)
    (U' : SupportedConfig G.S' (fineSet G.S' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))) N)
    {x : Site (SequenceAverages.N0 G.T)} (hx : G.T.ef x ∈ cube0 G.S G.n k) :
    CubeChart.ghat (Q.transport G.S' G.hL hmM hmcS) G.n hjk' (imgIdx hmM hvd hdN hdN' k hkX) q' U' (G.τ.map x) =
      CubeChart.ghat Q G.n G.hjk k q U x := by
  have hd := deep_of_F3 hab hR k hsub
  obtain ⟨hΩ, hΩX⟩ := cube0_minimal hmM hvd hdN hdN' h10 h10' Q hmcS k hd hkX
  have hxp := centre_mem_cube0 Q G.hjk k (x := x) hx
  have hū := G.blockConst_cubeU_map_of (k := k) (k' := imgIdx hmM hvd hdN hdN' k hkX) (hn := G.hjk) (hn' := hjk')
    q q' hmM hmcS hΩ hΩX (by omega) x (cubeR (SequenceAverages.hS G.T) G.n)
    (fun w hw => cube0_box k hd x hx w hw)
    (by have := cubeR_top (G := G) (G.n + 1) le_rfl; have := Int.natCast_nonneg (fdRad (SequenceAverages.hS G.T) (G.n + 1) 0); omega)
    (cubeStep_u hmM hvd hdN hdN' h10 h10' hab hR k hsub hkX q q' hU hxp)
  exact G.ghat_map_of q q' U U' (cubeStep_u hmM hvd hdN hdN' h10 h10' hab hR k hsub hkX q q' hU hx) hū

variable (hGc : IsClosed Gg.mats) {L₀ : ℕ} (P₀ : DerivedConstants hG L₀) (hP₀ : P₀.Good)
  (hSame : Q.P.SameNumbers P₀) (c : CubeChart Q G.n G.hjk k)
  (c' : CubeChart (Q.transport G.S' G.hL hmM hmcS) G.n hjk' (imgIdx hmM hvd hdN hdN' k hkX))
  (hB : ‖CubeChart.B Q G.n G.hjk k q‖ < Q.P.C_d * cubeEps G.S Q)
  (hBl : ∀ d, CubeChart.B Q G.n G.hjk k q d ∈ Gg.lieC)

include hmM hvd hdN hdN' h10 h10' hGc hab hR hsub P₀ hP₀ hSame hU hB hBl in
/-- **`w''` is carried at the sites of `□₀`.** -/
theorem cubeStep_w'' {x : Site (SequenceAverages.N0 G.T)} (hx : G.T.ef x ∈ cube0 G.S G.n k) :
    c'.w'' q' (G.τ.map x) = c.w'' q x := by
  have hd := deep_of_F3 hab hR k hsub
  obtain ⟨hΩ, hΩX⟩ := cube0_minimal hmM hvd hdN hdN' h10 h10' Q hmcS k hd hkX
  have hRN : 2 * (cubeR (SequenceAverages.hS G.T) G.n : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
    have := cubeR_N (G := G) h10; have := Int.natCast_nonneg (cubeR (SequenceAverages.hS G.T) G.n); omega
  have hRN' : 2 * (cubeR (SequenceAverages.hS G.T) G.n : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    have := cubeR_N' (G := G) hmM h10'; have := Int.natCast_nonneg (cubeR (SequenceAverages.hS G.T) G.n); omega
  refine G.w''_map_of (k := k) (k' := imgIdx hmM hvd hdN hdN' k hkX) (hn := G.hjk) (hn' := hjk') q q' hmM hmcS c c'
    hΩ hΩX (by omega) x (cubeR (SequenceAverages.hS G.T) G.n) (fun w hw => ⟨cube0_box k hd x hx w hw, fun ν => ?_⟩)
    cubeR_top cubeR_chain hRN hRN'
  exact G.Z_map_of c c' q q' ν (cubeStep_h hmM hvd hdN hdN' h10 h10' hGc hab hR k hsub hkX Q hmcS P₀ hP₀ hSame c c' q q' hU
    hB hBl (cube0_box k hd x hx w hw) ν)

include hmM hvd hdN hdN' h10 h10' hGc hab hR hsub P₀ hP₀ hSame hU hB hBl in
/-- **`w = w''⁻¹ĝu` is carried at the sites of `□₀`.** -/
theorem cubeStep_w (U : SupportedConfig G.S (fineSet G.S (cube0 G.S G.n k)) N)
    (U' : SupportedConfig G.S' (fineSet G.S' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))) N)
    {x : Site (SequenceAverages.N0 G.T)} (hx : G.T.ef x ∈ cube0 G.S G.n k) :
    c'.w q' U' (G.τ.map x) = c.w q U x :=
  G.w_map_of c c' q q' U U'
    (cubeStep_w'' hmM hvd hdN hdN' h10 h10' hab hR k hsub hkX Q hmcS q q' hU hGc P₀ hP₀ hSame c c' hB hBl hx)
    (cubeStep_ghat hmM hvd hdN hdN' h10 h10' hab hR k hsub hkX Q hmcS q q' hU U U' hx)
    (cubeStep_u hmM hvd hdN hdN' h10 h10' hab hR k hsub hkX q q' hU hx)

include hmM hvd hdN hdN' h10 h10' hGc hab hR hsub P₀ hP₀ hSame hU hB hBl in
/-- **`Θ = wT_𝐔` is carried at the sites of `□₀`** for the gauges `g`, `g'` of the charts (`g.w = c.w`). -/
theorem cubeStep_theta {α₀ α₁ : ℝ} {xb : Site (SequenceAverages.N0 G.S)} {xb' : Site (SequenceAverages.N0 G.S')}
    (g : CubeGauge Q G.n G.hjk k α₀ α₁ xb)
    (g' : CubeGauge (Q.transport G.S' G.hL hmM hmcS) G.n hjk' (imgIdx hmM hvd hdN hdN' k hkX) α₀ α₁ xb')
    (hgw : ∀ q U A', g.w q U A' = c.w q U) (hgw' : ∀ q U A', g'.w q U A' = c'.w q U)
    (U : SupportedConfig G.S (fineSet G.S (cube0 G.S G.n k)) N)
    (U' : SupportedConfig G.S' (fineSet G.S' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))) N)
    (A' : XBonds G.S (cube0 G.S G.n k) → Matrix (Fin N) (Fin N) ℂ)
    (A'' : XBonds G.S' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) → Matrix (Fin N) (Fin N) ℂ)
    {x : Site (SequenceAverages.N0 G.T)} (hx : G.T.ef x ∈ cube0 G.S G.n k) :
    cubeTheta g' q' U' A'' (G.τ.map x) = cubeTheta g q U A' x := by
  have hd := deep_of_F3 hab hR k hsub
  obtain ⟨hΩ, hΩX⟩ := cube0_minimal hmM hvd hdN hdN' h10 h10' Q hmcS k hd hkX
  have hRN : 2 * (cubeR (SequenceAverages.hS G.T) G.n : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
    have := cubeR_N (G := G) h10; have := Int.natCast_nonneg (cubeR (SequenceAverages.hS G.T) G.n); omega
  have hRN' : 2 * (cubeR (SequenceAverages.hS G.T) G.n : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    have := cubeR_N' (G := G) hmM h10'; have := Int.natCast_nonneg (cubeR (SequenceAverages.hS G.T) G.n); omega
  have hw : g'.w q' U' A'' (G.τ.map x) = g.w q U A' x := by
    rw [hgw', hgw]
    exact cubeStep_w hmM hvd hdN hdN' h10 h10' hab hR k hsub hkX Q hmcS q q' hU hGc P₀ hP₀ hSame c c' hB hBl U U' hx
  have hT := G.blockChainTransport_map G.hjk hjk' Q.mc_le hmcS (cube0 G.S G.n k)
    (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) Q.m₁_le hΩ hΩX (by omega) (pairConfig G.S q)
    (pairConfig G.S' q') x (cubeR (SequenceAverages.hS G.T) G.n)
    (fun w hw => ⟨cube0_box k hd x hx w hw, fun ν => by rw [G.σ_fix ν]; exact hU _ (cube0_box k hd x hx w hw) ν⟩)
    (by have := cubeR_top (G := G) (G.n + 1) le_rfl; have := Int.natCast_nonneg (fdRad (SequenceAverages.hS G.T) (G.n + 1) 0); omega)
    cubeR_chain hRN hRN' (Or.inl DirFixed.σ_eq)
  exact G.cubeTheta_map_of g g' q q' U U' A' A'' hw hT

end WGrid
end GridMaps
end CoreLean
