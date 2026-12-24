module

public import CoreLean.RegionalAverageScaled
public import CoreLean.SFScalarTransportAnalytic

@[expose] public section

/-! Logarithm charts and block transports from an already constructed regional level chart. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks RegularAverages AxialStraightLattice
  BoxGeometry LatticeKappa LatticePaths RelativeAverage

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "h[" S "]" => SequenceAverages.hS S
local notation "sites[" S "]" => MultiscaleAverages.nn (h[S]) (SeqDom.mT S) (SeqDom.k S)
local notation "base[" S "," j "," hy "]" =>
  LevelsBridge.baseOf (h[S]) (SeqDom.mT S) (SeqDom.k S) (c0Of S hy) j
local notation "M[" S "," U "]" =>
  fun l => MultiscaleAverages.Mpow (h[S]) (SeqDom.mT S) (SeqDom.k S) (fun _ => True) (fun W : GLN => LogM (W : Mat)) U l

/-- The smallness in the regional data bounds either part by its common cutoff. -/
theorem regionalLevelData_bounds {h m k j : ℕ} {μ : Fin 4} {e : ℝ}
    {base : ∀ l, Site (MultiscaleAverages.nn h m k l)}
    {V : ∀ l, Config N (MultiscaleAverages.nn h m k l)}
    (he : 0 ≤ e) (d : RegionalLevelData base j μ V e) (l : ℕ) (hl : l < j) :
    0 ≤ d.curvature l ∧ 0 ≤ d.size l ∧ d.curvature l + d.size l ≤ e := by
  obtain ⟨hC,hA,hCA⟩ := d.small l hl
  have hL : (1 : ℝ) ≤ ((2*h+1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2*h+1 by omega)
  have hPow := inv_le_one_of_one_le₀ (one_le_pow₀ hL (n := j-l))
  exact ⟨hC,hA,hCA.trans (mul_le_of_le_one_right he hPow)⟩

/-- The logarithm charts only require the local box data. -/
theorem regional_average_boxes_good (h : ℕ) :
    ∃ e : ℝ, 0 < e ∧ ∀ {m k j : ℕ} (μ : Fin 4)
      (hn : ∀ l, 4*h+4 ≤ MultiscaleAverages.nn h m k l)
      {base : ∀ l, Site (MultiscaleAverages.nn h m k l)}
      {V : ∀ l, Config N (MultiscaleAverages.nn h m k l)},
      RegionalLevelData base j μ V e → SFAnalytic.AveragingBoxesGood base j μ V := by
  obtain ⟨e,he,hGood⟩ := SFAnalytic.averagingBoxesGood_of_perturbed_levels (N := N) h
  refine ⟨e,he,?_⟩
  intro m k j μ hn base V d
  exact hGood hn base j μ d.reference V d.relative d.curvature d.size d.isGaugeField
    (fun l hl => by
      obtain ⟨hC,hA,h⟩ := regionalLevelData_bounds he.le d l hl
      exact ⟨hC,hA,(le_add_of_nonneg_right hA).trans h,(le_add_of_nonneg_left hC).trans h⟩)
    (fun l hl ν x hx h₀ h₁ => d.agrees l hl ν x ⟨hx,h₀,h₁⟩)
    (fun l hl ρ x hx h₀ h₁ => d.boxBounds l hl ρ x ⟨hx,h₀,h₁⟩)

/-- The regional data give the physical transport bounds on the actual
averaging row, through the existing transport estimates. -/
theorem regional_average_transport (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ e : ℝ, 0 < e ∧ ∀ S : SeqDom, h[S] = h →
      (∀ l, 4*h[S]+4 ≤ sites[S] l) → G.carrier ≤ G.complexified →
      ∀ (U : Config N (SequenceAverages.N0 S)) (j : ℕ) (y : Fine[S]) (hy : InLat S.L j y),
      j ≤ S.k → ∀ μ : Fin 4,
      ∀ d : RegionalLevelData (base[S,j,hy]) j μ (M[S,U]) e,
      (∀ l, IsGField G (d.reference l)) →
      (∀ l < j, ∀ i x, d.relative l i x ∈ G.lieC) →
      ∀ x : Fine[S], Wlev S U j y hy x ∈ G.complexified ∧
        ∀ Z : Mat, ‖Ad (Wlev S U j y hy x) Z‖ ≤ 2*‖Z‖ ∧
          ‖Ad (Wlev S U j y hy x)⁻¹ Z‖ ≤ 2*‖Z‖ := by
  obtain ⟨cB,CB,hB,hCB,hNorm⟩ := RelativeAverage.block_transports_bound (N := N) G hGc h hh
  obtain ⟨cW,hW,hMem⟩ := RelativeAverage.block_transports_mem_Gc_region G hGc
    (GaugeGroup.lieInput_of_isClosed hGc) h
  let e := min cB (min (Real.log 2 / (2*(CB+1))) (cW / (8*(h : ℝ)+1)))
  have hCB₁ : 0 < 2*(CB+1) := by positivity
  have hh₀ : 0 < 8*(h : ℝ)+1 := by positivity
  have he : 0 < e := lt_min hB (lt_min (div_pos (Real.log_pos (by norm_num)) hCB₁) (div_pos hW hh₀))
  have heB : e ≤ cB := min_le_left _ _
  have heLog : 2*CB*e ≤ Real.log 2 := by
    have h₁ : e ≤ Real.log 2 / (2*(CB+1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h₂ : e*(2*(CB+1)) ≤ Real.log 2 := (le_div_iff₀ hCB₁).1 h₁
    nlinarith only [h₂, he.le]
  have heW : e*(8*(h : ℝ)+1) ≤ cW :=
    (le_div_iff₀ hh₀).1 ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨e,he,?_⟩
  intro S hSame hn hGG U j y hy hj μ d hGd hAd x
  subst h
  let h := h[S]
  let base := base[S,j,hy]
  let V := M[S,U]
  have hCurv (l : ℕ) (hl : l < j) :
      0 ≤ d.curvature l ∧ 0 ≤ d.size l ∧ d.curvature l + d.size l ≤ e :=
    regionalLevelData_bounds he.le d l hl
  have hUV (l : ℕ) (hl : l < j) (ν : Fin 4) (x' : Fin 4 → ℤ)
      (hx : Lat (Lz h) l x') (h₀ : Rg h j μ l x')
      (h₁ : Rg h j μ l (x' + Lz h^l • Pi.single ν 1)) :
      V l ν (img h (base l) l x') = AverageHolo.moveC (d.reference l) (d.relative l) ν (img h (base l) l x') :=
    d.agrees l hl ν x' ⟨hx,h₀,h₁⟩
  have hBox (l : ℕ) (hl : l < j) (ν : Fin 4) (x' : Fin 4 → ℤ)
      (hx : Lat (Lz h) (l+1) x') (h₀ : Rg h j μ (l+1) x')
      (h₁ : Rg h j μ (l+1) (x' + Lz h^(l+1) • Pi.single ν 1)) :=
    d.boxBounds l hl ν x' ⟨hx,h₀,h₁⟩
  let path : Fin j → BlockPaths.Pts h := (RelativeAverage.ptEquiv h j).symm
    (fun σ => ⟨SmallFieldBlocks.psi S.toDomSeq j y x σ % (2*h+1)^j, Nat.mod_lt _ (by positivity)⟩)
  have hTop : Rg h j μ j (0 : Fin 4 → ℤ) := (RB_top S j μ).2.1
  have hBound := hNorm j μ (sites[S]) hn base d.reference V d.relative d.curvature d.size e
    hGd
    hUV hBox (fun l hl => by
      obtain ⟨hC,hA,hSum⟩ := hCurv l hl
      exact ⟨hC,hA,((le_add_of_nonneg_right hA).trans hSum).trans heB,
        (le_add_of_nonneg_left hC).trans (d.small l hl).2.2⟩)
    he.le heB heLog j le_rfl 0 (fun _ => dvd_zero _) hTop path
  have hG := hMem j μ (sites[S]) hn base d.reference V d.relative d.curvature d.size
    hGd
    hUV hBox (fun l hl => by
      obtain ⟨hC,hA,hSum⟩ := hCurv l hl
      have h₁ := (le_add_of_nonneg_right hA).trans hSum
      have h₂ := (le_add_of_nonneg_left hC).trans hSum
      exact ⟨hC,hA,h₁.trans (by nlinarith only [heW,he.le]),
        (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans (by nlinarith only [heW,he.le])⟩)
    (fun l hl i x' _ _ _ => hAd l hl i (img h (base l) l x')) hGG
    j le_rfl 0 (fun _ => dvd_zero _) hTop path
  exact ⟨hG,hBound⟩

end CoreLean.SFBounds

end
