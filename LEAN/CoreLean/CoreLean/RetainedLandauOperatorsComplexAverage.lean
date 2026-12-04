import CoreLean.PairQuadraticProbeLevels
import CoreLean.RelativeAverageCoreAnalytic
import CoreLean.PairDirichletLevelData

/-! The complex Lie structure of layer averages at regular relative fields. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage
  RegularAverages AxialStraightLattice SFBounds BlockFormDirichlet.LayerBump
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
omit [NeZero N] in
-- Pull the local Lie ray estimate through the closed family of averaging boxes.
/-- The raw layer average preserves complex Lie values on a regional
chain with group-valued reference fields and Lie-valued relative fields. -/
theorem retained_landau_Qseq_complex_of_regional (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (L : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : SeqDom, S.L = L →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ (V : Config N (SequenceAverages.N0 S)) (c : LBond S) (e : ℝ), 0 ≤ e → e ≤ δ →
      ∀ d : LayerAverageLevelData S V c e,
        (∀ l < c.scale, LatticeKappa.IsGField G (d.reference l)) →
        (∀ l < c.scale, ∀ i x, d.relative l i x ∈ G.lieC) →
        ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lieC) →
          Qseq S (fun _ => True) logM V A c ∈ G.lieC := by
  classical
  choose c₀ hc₀ hRay using fun i : Fin 4 => rayAt_of_regular G hGc ((L - 1) / 2) i
  let δ := Finset.univ.inf' Finset.univ_nonempty c₀
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).2 fun i _ => hc₀ i
  refine ⟨δ, hδ, ?_⟩
  intro S hSL hn V c e he heδ d hGref hGrel A hA
  let h := hS S
  let base := layerChartBase S c
  let R (l : ℕ) : Set (Fin 4 × Site (nn h S.mT S.k l)) :=
    {b | ∃ x, RB h c.scale c.1.2.2 l x b.1 ∧ b.2 = img h (base l) l x}
  have hEq : h = (L - 1) / 2 := by simp [h, hS, hSL]
  have hBase (l : ℕ) (hl : l < c.scale) :
      up h S.mT S.k l (base (l + 1)) = base l :=
    LevelsBridge.base_up h S.mT S.k _ c.scale l hl (hl.trans_le c.property.1)
  have hClosed : LocalLevels.ConeClosed h S.mT S.k R c.scale := by
    rintro l hl ρ y ⟨x, hx, rfl⟩ ν z hz hz'
    rw [LevelsBridge.up_img h S.mT S.k base l (hl.trans_le c.property.1) (hBase l hl) x hx.1] at hz hz'
    obtain ⟨x', hLat, h₁, h₂, hImg⟩ := box_site (hn l) (base l) hx.1 hx.2.1 hx.2.2 ⟨hz,hz'⟩
    exact ⟨x', ⟨hLat, h₁, h₂⟩, hImg⟩
  have hLocal : ∀ l < c.scale, ∀ ρ y, (ρ, y) ∈ R (l + 1) →
      LocalLevels.RayAt G (Mpow h S.mT S.k (fun _ => True) logM V l)
        (up h S.mT S.k l y) ρ h := by
    rintro l hl ρ y ⟨x, hx, rfl⟩
    rw [LevelsBridge.up_img h S.mT S.k base l (hl.trans_le c.property.1) (hBase l hl) x hx.1]
    obtain ⟨hc, hs, hcs⟩ := d.small l hl
    have hpow : ((((2 * h + 1 : ℕ) : ℝ)) ^ (c.scale - l))⁻¹ ≤ 1 := by
      apply inv_le_one_of_one_le₀
      apply one_le_pow₀
      exact_mod_cast (show 1 ≤ 2 * h + 1 by omega)
    have hSmall : d.curvature l + d.size l ≤ c₀ ρ :=
      hcs.trans ((mul_le_of_le_one_right he hpow).trans (heδ.trans (Finset.inf'_le _ (Finset.mem_univ ρ))))
    obtain ⟨hPlaqs, hSize⟩ := d.boxBounds l hl ρ x hx
    have hAgree (ν : Fin 4) (z : Site (nn h S.mT S.k l))
        (hz : InBoxB (img h (base l) l x) h ρ z)
        (hz' : InBoxB (img h (base l) l x) h ρ (z + unit _ ν)) :
        Mpow h S.mT S.k (fun _ => True) logM V l ν z =
          AverageHolo.moveC (d.reference l) (d.relative l) ν z := by
      obtain ⟨w, hw, h₁, h₂, rfl⟩ := box_site (hn l) (base l) hx.1 hx.2.1 hx.2.2 ⟨hz,hz'⟩
      exact d.agrees l hl ν w ⟨hw, h₁, h₂⟩
    have hRayₕ := @hRay ρ (nn h S.mT S.k l) inferInstance
    rw [← hEq] at hRayₕ
    exact hRayₕ (d.reference l) (hGref l hl) (hn l) _ (d.curvature l) (d.size l) hc hs
      (by linarith) (by linarith) hPlaqs (d.relative l) (hGrel l hl) hSize _ hAgree
  have hTop : (c.1.2.2, crd S c.scale c.1.2.1) ∈ R c.scale := by
    have hCr := crd_ef S c.property.1 (initialFine_inLat S c)
    rw [ef_initialFine] at hCr
    change crd S c.scale c.1.2.1 = base c.scale at hCr
    refine ⟨0, RB_top S _ _, ?_⟩
    rw [img_top, hCr]
  rw [Qseq_apply]
  exact LocalLevels.Qcomp_mem_cone h S.mT S.k hG _ logM V R c.scale c.property.1 hClosed hLocal
    (fun i x _ => hA i x) c.scale le_rfl _ _ hTop

set_option maxRecDepth 4096 in
/-- At every sufficiently small regular wide pair, the physical layer
average preserves the complexified Lie algebra. -/
theorem retained_landau_Qseq_complex_of_wide_regular (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → 21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))}, WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (X : Form1 N (SequenceAverages.N0 S)) (α₁ : ℝ), 0 ≤ α₁ →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
        (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC) →
        (S.L : ℝ)^S.mM * α₀ + α₁ ≤ a →
        let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
        ∀ A : Form1 N (SequenceAverages.N0 S),
          (∀ i x, A i x ∈ G.lieC) → ∀ c, Qseq S (fun _ => True) logM V A c ∈ G.lieC := by
  obtain ⟨δ, hδ, hQ⟩ := retained_landau_Qseq_complex_of_regional G hGc hG L
  obtain ⟨a, ha, hData⟩ := layerAverageLevelData_of_wide_regular_lie G hGc hconn L hL hδ
  refine ⟨a, ha, ?_⟩
  intro S hSL hR hn ΩD hWide U α₀ hα₀ hU hReg X α₁ hα₁ hX hXc hSmall V A hA c
  obtain ⟨d⟩ := hData S hSL hR hn hWide U α₀ hα₀ hU hReg X hXc α₁ hα₁ hX hSmall c
  exact hQ S hSL hn V c δ hδ.le le_rfl d.val d.property.1 d.property.2 A hA

end

end CoreLean.WalkLocal
