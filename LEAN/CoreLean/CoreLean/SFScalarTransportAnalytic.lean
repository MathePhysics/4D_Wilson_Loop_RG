import CoreLean.SFAnalyticTorus
import CoreLean.RelativeAverageKernelsTransports

/-! Analyticity of the scalar transports on one averaging region. -/

namespace CoreLean.SFAnalytic

open Lattices MultiscaleAverages RelativeAverage BoxGeometry AxialStraightLattice BlockPaths
  LatticePaths RegularAverages AverageHolo AxialReference
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {h m k : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- At each bond of a regional coarse lattice, both transports and the
averaging loops stay in the logarithm chart. -/
def AveragingBoxesGood (base : ∀ l, Site (nn h m k l)) (j : ℕ) (μ : Fin 4)
    (V : ∀ l, Config N (nn h m k l)) : Prop :=
  ∀ l < j, ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h j μ (l + 1) x →
    Rg h j μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
    let z := img h (base l) l x
    GoodAt (V l) z h ∧ GoodAt (V l) (cPlus z ρ h) h ∧ LoopsGood (V l) z ρ h

set_option maxHeartbeats 2400000 in
-- The local core conditions are transferred to the actual level field.
/-- Small plaquettes in the reference field and small relative links give
the logarithm conditions on all the regional boxes. -/
theorem averagingBoxesGood_of_perturbed_levels (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {m k : ℕ} (hn : ∀ l, 4 * h + 4 ≤ nn h m k l)
        (base : ∀ l, Site (nn h m k l)) (j : ℕ) (μ : Fin 4)
        (U V : ∀ l, Config N (nn h m k l))
        (A : ∀ l, Fin 4 → Site (nn h m k l) → Mat) (a₀ a₁ : ℕ → ℝ),
      (∀ l, (U l).IsGaugeField) →
      (∀ l < j, 0 ≤ a₀ l ∧ 0 ≤ a₁ l ∧ a₀ l ≤ c ∧ a₁ l ≤ c) →
      (∀ l < j, ∀ ν x, Lat (Lz h) l x → Rg h j μ l x →
         Rg h j μ l (x + Lz h ^ l • Pi.single ν 1) →
         V l ν (img h (base l) l x) = moveC (U l) (A l) ν (img h (base l) l x)) →
      (∀ l < j, ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h j μ (l + 1) x →
        Rg h j μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        let y := img h (base l) l x
        (∀ ν κ z, LatticePaths.PlaqIn (LatticePaths.boxR y (loD h) (hiD h ρ ρ)) ν κ z →
          hs ((plaq (U l) ν κ z : Mat) - 1) ≤ a₀ l) ∧
        (∀ ν z, BoxBond y h ρ ν z → ‖A l ν z‖ ≤ a₁ l)) →
      AveragingBoxesGood base j μ V := by
  classical
  choose c hpos hcore using fun ρ : Fin 4 => core_good (N := N) h ρ
  let c₀ := Finset.univ.inf' Finset.univ_nonempty c
  have hc : 0 < c₀ := (Finset.lt_inf'_iff _).2 fun ρ _ => hpos ρ
  refine ⟨c₀, hc, ?_⟩
  intro m k hn base j μ U V A a₀ a₁ hU ha hUV hBox l hl ρ x hx h0 h1
  let y := img h (base l) l x
  have hρ : c₀ ≤ c ρ := Finset.inf'_le _ (Finset.mem_univ ρ)
  obtain ⟨hpl, hAnorm⟩ := hBox l hl ρ x hx h0 h1
  obtain ⟨ha₀, ha₁, ha₀c, ha₁c⟩ := ha l hl
  obtain ⟨hG₀, hG₁, hGloop, _⟩ := hcore ρ (U l) (hU l) (hn l) y (a₀ l) (a₁ l)
    ha₀ ha₁ (ha₀c.trans hρ) (ha₁c.trans hρ) hpl (A l) hAnorm
  have hn₂ : 4 * h + 2 ≤ nn h m k l := le_trans (by omega) (hn l)
  have hAgree (ν : Fin 4) (z : Site (nn h m k l)) (hz : BoxBond y h ρ ν z) :
      V l ν z = moveC (U l) (A l) ν z := by
    obtain ⟨w, hw, hw₀, hw₁, rfl⟩ := box_site (hn l) (base l) hx h0 h1 hz
    exact hUV l hl ν w hw hw₀ hw₁
  refine ⟨?_, ?_, (loopsGood_local hn₂ fun ν z hz hz' => hAgree ν z ⟨hz, hz'⟩).2 hGloop⟩
  · exact (goodAt_local hn₂ fun ν z hz hz' => hAgree ν z ⟨Or.inl hz, Or.inl hz'⟩).2 hG₀
  · exact (goodAt_local hn₂ fun ν z hz hz' =>
      hAgree ν z ⟨Or.inr (bp_of_bm_plus hn₂ hz), Or.inr (bp_of_bm_plus hn₂ hz')⟩).2 hG₁

/-- The principal-average recursion has good logarithm data throughout
the averaging cone whenever its boxes have the required logarithms. -/
theorem QGood1_of_averagingBoxesGood {j : ℕ} {μ : Fin 4} (hj : j ≤ k)
    (hn : ∀ l, 4 * h + 4 ≤ nn h m k l) (base : ∀ l, Site (nn h m k l))
    (hbase : ∀ l < j, up h m k l (base (l + 1)) = base l)
    (U : Config N (nn h m k 0)) :
    let V (l : ℕ) := Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) U l
    AveragingBoxesGood base j μ V →
    ∀ l ≤ j, ∀ ρ x, Lat (Lz h) l x → Rg h j μ l x →
      Rg h j μ l (x + Lz h ^ l • Pi.single ρ 1) →
      SFCov.QGood1 h m k U l ρ (img h (base l) l x) := by
  intro V hBoxes
  intro l
  induction l with
  | zero => intros; trivial
  | succ l ih =>
      intro hl ρ x hx h0 h1
      have hlt : l < j := by omega
      have hup := LevelsBridge.up_img h m k base l (hlt.trans_le hj) (hbase l hlt) x hx
      change (let z := up h m k l (img h (base (l + 1)) (l + 1) x)
        GoodAt (V l) z h ∧ GoodAt (V l) (cPlus z ρ h) h ∧
        LoopsGood (V l) z ρ h ∧
        ∀ ν z', BoxBond z h ρ ν z' → SFCov.QGood1 h m k U l ν z')
      rw [hup]
      obtain ⟨hG₀, hG₁, hLoop⟩ := hBoxes l hlt ρ x hx h0 h1
      refine ⟨hG₀, hG₁, hLoop, fun ν z hz => ?_⟩
      obtain ⟨x', hx', hx₀, hx₁, rfl⟩ := box_site (hn l) (base l) hx h0 h1 hz
      exact ih hlt.le ν x' hx' hx₀ hx₁

set_option maxHeartbeats 3300000 in
-- Dependence is checked only on the bonds of a block before evaluating its transport.
/-- The composite transports of an averaging region are analytic when the
fine links are analytic and the level boxes satisfy the logarithm conditions. -/
theorem WB_analyticAt_of_boxes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {j : ℕ} {μ : Fin 4} (hj : j ≤ k)
    (hn : ∀ l, 4 * h + 4 ≤ nn h m k l) (base : ∀ l, Site (nn h m k l))
    (hbase : ∀ l < j, up h m k l (base (l + 1)) = base l)
    (U : E → Config N (nn h m k 0)) (p₀ : E)
    (hU : ∀ ρ z, AnalyticAt ℂ (fun p => (U p ρ z : Mat)) p₀) :
    let V (p : E) (l : ℕ) := Mpow h m k (fun _ => True) (fun W => LogM (W : Mat)) (U p) l
    AveragingBoxesGood base j μ (V p₀) →
    ∀ l ≤ j, ∀ y, Lat (Lz h) l y → Rg h j μ l y →
      ∀ path : Fin l → Pts h,
        AnalyticAt ℂ (fun p => (WB h (nn h m k) base (V p) l y path : Mat)) p₀ := by
  classical
  intro V hBoxes
  have hCone := QGood1_of_averagingBoxesGood hj hn base hbase (U p₀) hBoxes
  intro l
  induction l with
  | zero =>
      intro _ _ _ _ _
      simp only [WB, Units.val_one]
      exact analyticAt_const
  | succ l ih =>
      intro hl y hy hR path
      have hlt : l < j := by omega
      have hn₂ : 4 * h + 2 ≤ nn h m k l := le_trans (by omega) (hn l)
      obtain ⟨x, b, hx, h0, h1, hEnd⟩ := rg_end_img (base l) hl hy hR
      let z := img h (base l) l y
      have hGood : GoodAt (V p₀ l) z h := by
        change GoodAt (V p₀ l) (img h (base l) l y) h
        rw [hEnd]
        obtain ⟨hG₀, hG₁, _⟩ := hBoxes l hlt μ x hx h0 h1
        cases b
        · simpa only [endW, Bool.false_eq_true, ite_false, ofs_zero] using hG₀
        · exact hG₁
      have hLocal (p : E) (ρ : Fin 4) (w : Site (nn h m k l))
          (hw : Bm z h w) (hw' : Bm z h (w + unit _ ρ)) :
          V p l ρ w = SFBounds.blockCfg h (V p l) z ρ w := by
        simp only [SFBounds.blockCfg, ite_eq_left (And.intro hw hw')]
      have hCut (ρ : Fin 4) (w : Site (nn h m k l)) :
          AnalyticAt ℂ (fun p => (SFBounds.blockCfg h (V p l) z ρ w : Mat)) p₀ := by
        simp only [SFBounds.blockCfg]
        split_ifs with hw
        · have hz : BoxBond (img h (base l) l x) h μ ρ w := by
            apply boxBond_of_end hn₂ b
            · simpa only [z, hEnd, endW] using hw.1
            · simpa only [z, hEnd, endW] using hw.2
          obtain ⟨w', hw', hw₀, hw₁, rfl⟩ := box_site (hn l) (base l) hx h0 h1 hz
          exact Mpow_analyticAt U hU hn l (hlt.le.trans hj) ρ _
            (hCone l hlt.le ρ w' hw' hw₀ hw₁)
        · exact analyticAt_const
      have hG := (goodAt_local hn₂ (hLocal p₀)).1 hGood
      have hT := trans_analyticAt (fun p => SFBounds.blockCfg h (V p l) z) hCut z h (path 0)
        (hG.1 (path 0)) ((hG.2 (path 0)).trans (by norm_num))
      have hT' : AnalyticAt ℂ (fun p => (trans (V p l) z h (path 0) : Mat)) p₀ :=
        hT.congr (Filter.Eventually.of_forall fun p =>
          congrArg (fun W : Matˣ => (W : Mat)) (trans_local hn₂ (hLocal p) (path 0)).symm)
      simp only [WB, Units.val_mul]
      exact hT'.fun_mul (ih hlt.le _ (lat_add_smul (lat_succ_le hy) _) (rg_site hR _) (Fin.tail path))

end CoreLean.SFAnalytic