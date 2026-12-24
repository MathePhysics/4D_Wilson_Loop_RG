module

public import CoreLean.LAKCube2

@[expose] public section

/-! # `ζ_□` of corresponding cubes at every site of `X̂`

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): the function `ζ_□` of a good cube of the step with `□̂₀ ⊂ Y` is
carried to the image cube at every site of `X̂` (`cubeStep_zeta_X`): where it does not vanish the site lies in `□₀`, whose
sites are deep since `□̂₀ ⊂ Y` (`deep_of_hat`); where it vanishes, so does the function of the image cube at the image,
for else the image would be a site of `□'₀`, the image of a site of `□₀` (`cube0_map`, the injectivity of `τ` on `X̂`).
So the three forms of the number `𝖼^{Z_τ}_τ` correspond at every bond of `X̂` (`cubeStep_forms_X`).
* `deep_of_hat`, `cubeStep_zeta_X`, `cubeStep_forms_X`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational RelativeAverage WalkLocal PairConcrete
  BlockFormDirichlet.LayerBump SequenceOperators StepCubes

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N] {Gg : GaugeGroup N} {hG : Gg.LieInput}

/-- **The fine sites of a set whose centre lies in `Y` are deep**: their boxes of the radius `12L^{m_M+n}` lie in
`X̂` (`site_cell_of_hat`, `near_deep`). -/
lemma deep_of_hat (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
    {Xs : Set (Tor (ellT G.T.L G.T.mT))} (hsub : hatCells G.S G.n G.mw G.hmw G.hC hab Xs ⊆ Y)
    {x : Site (SequenceAverages.N0 G.T)} (hx : G.T.ef x ∈ Xs) :
    ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) → ofs x w ∈ G.X := by
  obtain ⟨c, hc, -, hxc⟩ := site_cell_of_hat hab hsub hx
  refine near_deep (hR.lat c hc) (hR.deep c hc) ?_
  have ha := CoreLean.SequenceAverages.a0_pos G.T
  have hPa : (0 : ℝ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T := by positivity
  have hm := mem_cell.1 hxc
  have hps : piSide (S := G.T) G.S.mM G.n = ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
    rw [WalkFamilies.piSide_eq]; rfl
  rw [hps] at hm
  linarith only [hm, hPa]

variable (hmM : G.S'.mM = G.S.mM)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
  (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
  (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
  (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
  (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
  (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
    3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
  {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) (k : Fin 4 → Fin (stepQ G.S G.n))
  (hsub : hatCells G.S G.n G.mw G.hmw G.hC hab (cube0 G.S G.n k) ⊆ Y)
  (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X)

include hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR hsub in
/-- **`ζ_□` is carried to the image cube at every site of `X̂`** (see the module documentation). -/
theorem cubeStep_zeta_X (hk : IsGood G.S G.n k) (hk' : IsGood G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) :
    zetaSite (S := G.S') (n := G.n) (some ⟨Fin.last G.n, ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩⟩) (G.τ.map x) =
      zetaSite (S := G.S) (n := G.n) (some ⟨Fin.last G.n, ⟨k, hk⟩⟩) x := by
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  have hmk' : G.n ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
  have hd := deep_of_F3 hab hR k hsub
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hzc : ∀ y : Site (SequenceAverages.N0 G.T), G.T.ef y ∈ cube0 G.S G.n k →
      zetaSite (S := G.S') (n := G.n) (some ⟨Fin.last G.n, ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩⟩) (G.τ.map y) =
        zetaSite (S := G.S) (n := G.n) (some ⟨Fin.last G.n, ⟨k, hk⟩⟩) y := fun y hy =>
    cubeStep_zeta hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s k hk hkX hk'
      fun w hw => deep_of_hat hab hR hsub hy w fun ν => (hw ν).trans (by linarith only [hP0])
  by_cases hz : zetaSite (S := G.S) (n := G.n) (some ⟨Fin.last G.n, ⟨k, hk⟩⟩) x = 0
  · rw [hz]
    by_contra hz'
    have h1 : G.T'.ef (G.τ.map x) ∈ cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX) :=
      zeta_ne_cube0 G.S' hmk' _ hk' hz'
    obtain ⟨hWX, hWW⟩ := cube0_map hmM hvd hdN hdN' h10 h10' k hd hkX
    have h2 : G.τ.map x ∈ G.T'.ef ⁻¹' cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX) := h1
    rw [← hWW] at h2
    obtain ⟨y, hy, hyx⟩ := h2
    have hyx' := G.τ.injOn (hWX hy) hx hyx
    subst hyx'
    exact hz' ((hzc y hy).trans hz)
  · exact hzc x (zeta_ne_cube0 G.S hmk k hk hz)

variable  (Q : PairSetting hG G.S) (hmcS : Q.mc ≤ G.S'.mT)
  (q : PairOn (N := N) G.S (cube0 G.S G.n k))
  (q' : PairOn (N := N) G.S' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)))
  (hU : ∀ y ∈ G.X, ∀ ν, pairConfig G.S' q' ν (G.τ.map y) = pairConfig G.S q ν y)
  (hGc : IsClosed Gg.mats) {L₀ : ℕ} (P₀ : DerivedConstants hG L₀) (hP₀ : P₀.Good)
  (hSame : Q.P.SameNumbers P₀) (c : CubeChart Q G.n G.hjk k)
  (c' : CubeChart (Q.transport G.S' G.hL hmM hmcS) G.n hjk' (imgIdx hmM hvd hdN hdN' k hkX))
  (hB : ‖CubeChart.B Q G.n G.hjk k q‖ < Q.P.C_d * cubeEps G.S Q)
  (hBl : ∀ d, CubeChart.B Q G.n G.hjk k q d ∈ Gg.lieC)


variable [G.DirFixed]

include hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR hsub hU hGc P₀ hP₀ hSame hB hBl in
/-- **The three forms of the number `𝖼^{Z_τ}_τ` correspond at the bonds of `X̂`**: `𝔥`, `𝐀' = Ad_Θ𝓗` on `□^{∼4}` and
`δ𝐀 = Ad_Θ(ζ_□𝓗)`, for `𝓗` carried on `X̂` and the gauges `g`, `g'` of the charts, at every bond of `X̂` (the hypothesis `hhA` of
`boxInt_map`). -/
theorem cubeStep_forms_X (hk : IsGood G.S G.n k) (hk' : IsGood G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))
    {α₀ α₁ : ℝ} {xb : Site (SequenceAverages.N0 G.S)} {xb' : Site (SequenceAverages.N0 G.S')}
    (g : CubeGauge Q G.n G.hjk k α₀ α₁ xb)
    (g' : CubeGauge (Q.transport G.S' G.hL hmM hmcS) G.n hjk' (imgIdx hmM hvd hdN hdN' k hkX) α₀ α₁ xb')
    (hgw : ∀ q U A', g.w q U A' = c.w q U) (hgw' : ∀ q U A', g'.w q U A' = c'.w q U)
    (U : SupportedConfig G.S (fineSet G.S (cube0 G.S G.n k)) N)
    (U' : SupportedConfig G.S' (fineSet G.S' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))) N)
    (A' : XBonds G.S (cube0 G.S G.n k) → Matrix (Fin N) (Fin N) ℂ)
    (A'' : XBonds G.S' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) → Matrix (Fin N) (Fin N) ℂ)
    (H : Form1 N (SequenceAverages.N0 G.S)) (H' : Form1 N (SequenceAverages.N0 G.S'))
    (hH : ∀ y ∈ G.X, ∀ ν, H' ν (G.τ.map y) = H ν y)
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (μ : Fin 4) (hx' : x + CoreLean.unit _ μ ∈ G.X) :
    c'.h q' μ (G.τ.map x) = c.h q μ x ∧
      cubeAp G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX) (cubeTheta g' q' U' A'') H' μ (G.τ.map x) =
        cubeAp G.S G.n k (cubeTheta g q U A') H μ x ∧
      cubeFieldA G.S' (cubeTheta g' q' U' A'')
          (zetaSite (S := G.S') (n := G.n) (some ⟨Fin.last G.n, ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩⟩)) H' μ
          (G.τ.map x) =
        cubeFieldA G.S (cubeTheta g q U A') (zetaSite (S := G.S) (n := G.n) (some ⟨Fin.last G.n, ⟨k, hk⟩⟩)) H μ x := by
  have hd := deep_of_F3 hab hR k hsub
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  have hΘ : ∀ y : Site (SequenceAverages.N0 G.T), G.T.ef y ∈ cube0 G.S G.n k →
      cubeTheta g' q' U' A'' (G.τ.map y) = cubeTheta g q U A' y := fun y hy =>
    cubeStep_theta hmM hvd hdN hdN' h10 h10' hab hR k hsub hkX Q hmcS q q' hU hGc P₀ hP₀ hSame c c' hB hBl g g'
      hgw hgw' U U' A' A'' hy
  have h4sub : ∀ y : Site (SequenceAverages.N0 G.T), G.T.ef y ∈ cube4 G.S G.n k → G.T.ef y ∈ cube0 G.S G.n k :=
    fun y hy => RetainedSmallField.cube4_sub_cube0 G.S hmk k hy
  refine ⟨cubeStep_h hmM hvd hdN hdN' h10 h10' hGc hab hR k hsub hkX Q hmcS P₀ hP₀ hSame c c' q q' hU hB hBl hx μ,
    cubeAp_map _ _ H H' μ (by
      have := cube4_bond_map hmM hvd hdN hdN' h10 h10' k hd hkX hx μ hx'
      rwa [G.σ_fix] at this)
      (fun hb => hΘ x (h4sub x hb.1)) (hH x hx μ),
    cubeFieldA_map _ _ _ _ H H' μ (cubeStep_zeta_X hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hsub hkX hk hk' hx)
      (fun hz => hΘ x (zeta_ne_cube0 G.S hmk k hk hz)) (hH x hx μ)⟩

end WGrid
end GridMaps
end CoreLean
